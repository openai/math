module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaExtension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator

/-!
# The bilinear paraproduct estimates

For frequencies ξ, η of coefficient and unknown, write L, J, I for
the brackets of ξ, η, ξ+η respectively.

* Absolute tail summation estimates. Trade powers of L/J^.8:
  nonpositive powers for the paraproduct, nonnegative for its complement.
* `Bilinear.Good`: symbol bound
    fee (L^(-n-1)+J^(-n-1)) L^r J^s I^(-t)
  up to constant gives H^r × H^s → H^t including a tame estimate.
* Check these bounds, including `ParaGain` for the complement
  (product minus paraproduct), splitting I ~ J and I, J ≲ L.
* Weak convergence of the tail series; locality.
* Gluing and the provider for ParaAPI.
* Physical-space estimates and the providers for ParaPhysAPI, ParaExtraAPI.
* Physical partial sum formula `ParaCfg.tendsto_high`.

See V.A4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

section
open scoped Extensions.Matrix Ultra.Grow

open Set Filter Topology Ultra Micro.Dyadic
open scoped ComplexConjugate FastInstances FastInstances.Normed

variable {n : ℕ}

/-! ## Symbol and tail estimates -/

namespace ParaCfg

lemma dyad_slow (k : ℕ) :
    dyad (slow k) ≤ dyad k ^ (0.8 : ℝ) ∧ dyad k ^ (0.8 : ℝ) ≤ dyad (slow k + 1) := by
  unfold dyad
  rw [← Real.rpow_natCast, ← Real.rpow_natCast _ k, ← Real.rpow_natCast _ (_ + 1),
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  · have : slow k * 5 ≤ 4 * k := by unfold slow; omega
    rify at this
    linarith
  · have : 4 * k ≤ (slow k + 1) * 5 := by unfold slow; omega
    rify at this
    push_cast
    linarith

lemma slow_pow (k : Hy ℕ) (a : ℝ) :
    dyad (slow k) ^ a ≐ dyad k ^ (0.8*a) := by
  have hp : Ev (0 < dyad k ^ (0.8 : ℝ)) :=
    .of_forall (Real.rpow_pos_of_pos (dyad_pos _) _)
  simp only [Real.rpow_mul (dyad_pos _).le]
  apply poweq (dp _) hp
  exact ⟨.of_le (.of_forall (dyad_pos _).le) (.of_forall (dyad_slow _).1),
    (Bound.of_le (hp.mono fun h => h.le) (.of_forall (dyad_slow _).2)).trans (dyad_cmp _).1⟩

end ParaCfg

open ParaCfg

namespace Patch

variable (p : Patch n)

def window (err : Bool) (k : ℕ) (ξ : V n) :=
  if err then 1 - p.μ (slow k) ξ else p.μ (slow k) ξ

def layer (err : Bool) (k : ℕ) (ξ η : V n) :=
  p.window err k ξ * p.δ k η

def base (err : Bool) (k : ℕ) (ξ η : V n) :=
  p.window err k ξ * p.μ k η

def tail (err : Bool) (S : Set ℕ) (ξ η : V n) :=
  ∑' k, S.indicator (fun l => p.layer err l ξ η) k

variable {err : Bool} {a : ℝ}

lemma window_price (k : Hy ℕ) (ξ : Hy (V n)) (ha : if err then 0 ≤ a else a ≤ 0) :
    ‖p.window err k ξ‖ ≲ brk ξ ^ a / dyad k ^ (0.8*a) := by
  simp only [div_eq_mul_inv]
  refine Bound.trans ?_ (.mul .rfl (slow_pow k a).inv.1)
  simp only [← div_eq_mul_inv]
  cases err
  · exact p.μ_lt _ _ ha
  · exact p.sub_μ_lt _ _ ha

lemma base_price (k : Hy ℕ) (ξ η : Hy (V n)) (ha : if err then 0 ≤ a else a ≤ 0)
    {b : ℝ} (hb : b ≤ 0) :
    ‖p.base err k ξ η‖ ≲ dyad k ^ (-0.8*a-b) * brk ξ ^ a * brk η ^ b := by
  refine ((p.window_price k ξ ha).zmul (p.μ_lt k η hb)).trans ?_
  ugrow [dp k, bp ξ, bp η]

lemma layer_l1 (ha : if err then 0 ≤ a else a ≤ 0) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ η : V n) (s : Finset ℕ),
      ∑ k ∈ s, dyad k ^ σ * ‖p.layer err k ξ η‖ ≤ C * (brk ξ ^ a * brk η ^ (σ-0.8*a)) := by
  have hw : ∃ C : ℝ, 0 < C ∧ ∀ k ξ,
      dyad k ^ σ * ‖p.window err k ξ‖ ≤ C * (brk ξ ^ a * dyad k ^ (σ-0.8*a)) :=
    unif₂ (fun _ _ => mul_nonneg (Real.rpow_nonneg (brk_nonneg _) _)
      (Real.rpow_nonneg (dyad_pos _).le _)) (fun k ξ => by ugrow [dp k, bp ξ, p.window_price k ξ ha])
  obtain ⟨C, hC, h⟩ := hw
  obtain ⟨D, hD, hd⟩ := p.annular_δ.l1 (σ-0.8*a)
  refine ⟨C*D, mul_pos hC hD, fun ξ η s => ?_⟩
  simp only [layer, norm_mul, ← mul_assoc]
  refine (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (h k ξ) (norm_nonneg _))).trans ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [mul_left_comm D (brk ξ ^ a)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd η s)
    (Real.rpow_nonneg (brk_nonneg _) _)) hC.le

lemma summable_layer (err ξ η) : Summable fun k => p.layer err k ξ η := by
  obtain ⟨_, _, h⟩ := p.layer_l1 (err := err) (a := 0) (by simp) 0
  simp only [Real.rpow_zero, one_mul] at h
  exact (summable_of_sum_le (fun _ => norm_nonneg _) (h ξ η)).of_norm

lemma hasSum_tail (err S ξ η) :
    HasSum (S.indicator (fun k => p.layer err k ξ η)) (p.tail err S ξ η) :=
  ((p.summable_layer ..).indicator _).hasSum

lemma tail_price (S : Hy (Set ℕ)) (j : Hy ℕ) (ξ η : Hy (V n))
    (ha : if err then 0 ≤ a else a ≤ 0)
    {σ : ℝ} (hs : Ev (∀ k ∈ S, dyad j ^ σ ≤ dyad k ^ σ)) :
    ‖p.tail err S ξ η‖ ≲ dyad j ^ (-σ) * brk ξ ^ a * brk η ^ (σ-0.8*a) := by
  obtain ⟨C, hC, h⟩ := p.layer_l1 ha σ
  apply normBound hC
  filter_upwards [hs] with i hs
  rw [mul_assoc, mul_left_comm C, Real.rpow_neg (dyad_pos _).le]
  apply (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (dyad_pos _) σ)).mpr
  refine le_of_tendsto' (((p.hasSum_tail ..).tendsto_sum_nat.norm).const_mul _) fun N => ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..)
    (Real.rpow_nonneg (dyad_pos _).le _)).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (fun k _ => ?_)) (h ξ η _)
  by_cases hk : k ∈ S
  · rw [indicator_of_mem hk]
    exact mul_le_mul_of_nonneg_right (hs k hk) (norm_nonneg _)
  · rw [indicator_of_notMem hk, norm_zero, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (dyad_pos _).le _) (norm_nonneg _)

lemma tail_finite (err) (s : Finset ℕ) :
    p.tail err s = ∑ k ∈ s, p.layer err k := by
  funext ξ η
  rw [tail, tsum_eq_sum (s := s) (fun k h => indicator_of_notMem h _)]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun _ hk => indicator_of_mem hk _)

lemma tail_split (err j) :
    p.tail err (Ioi j) + p.tail err (Iic j) = p.tail err univ := by
  funext ξ η
  refine ((p.hasSum_tail err (Ioi j) ξ η).add (p.hasSum_tail err (Iic j) ξ η)).unique ?_
  refine (p.hasSum_tail err univ ξ η).congr_fun fun k => ?_
  rcases lt_or_ge j k with h|h
  · simp [indicator, h, not_le.mpr h]
  · simp [indicator, h, not_lt.mpr h]

lemma tail_partition (j ξ η) :
    (p.tail false (Ioi j) ξ η + p.base false j ξ η) +
    (p.tail true (Ioi j) ξ η + p.base true j ξ η) = 1 := by
  rw [add_add_add_comm]
  have hb : p.base false j ξ η + p.base true j ξ η = p.μ j η := by simp [base, window]; ring
  rw [hb, ← prev_succ, ← sum_δ]
  refine (((p.hasSum_tail ..).add (p.hasSum_tail ..)).add
    (hasSum_subtype_iff_indicator.mp ((Finset.range (j+1)).hasSum (fun k => p.δ k η)))).unique ?_
  refine (p.hasSum_δ η).congr_fun fun k => ?_
  rcases lt_or_ge j k with h|h
  · simp [indicator, h, not_le.mpr h, layer, window]; ring
  · simp [indicator, h, not_lt.mpr h]

end Patch

namespace ParaCfg

variable (c : ParaCfg n) (p : Patch n)

def baseline : V n → V n → ℂ :=
  if c.coarse then p.base false c.start else 0

lemma symbol_split :
    c.symbol p = p.tail false (Ioi c.start) + c.baseline p := by
  funext ξ η
  simp only [symbol, Pi.add_apply]
  apply HasSum.tsum_eq
  have hb : HasSum (fun k => if c.start = k then c.baseline p ξ η else 0) (c.baseline p ξ η) :=
    hasSum_ite_eq' _ _
  refine ((p.hasSum_tail ..).add hb).congr_fun fun k => ?_
  simp only [input, indicator, mem_Ioi]
  split
  next h => simp [Patch.layer, Patch.window, h.ne]
  by_cases hk : c.start = k
  · subst k
    cases hc : c.coarse <;> simp [hc, baseline, Patch.base, Patch.window]
  · simp [hk]

lemma symbol_neg (ξ η) : c.symbol p (-ξ) (-η) = conj (c.symbol p ξ η) := by
  simp only [symbol, Complex.conj_tsum]
  apply tsum_congr
  intro k
  unfold input
  split_ifs <;> simp [Patch.δ_neg, Patch.μ_neg]

lemma symbol_tail (hc : c.coarse = false) : c.symbol p = p.tail false (Ioi c.start) := by
  simp [symbol_split, baseline, hc]

lemma symbol_complement (hc : c.coarse) :
    1 - c.symbol p = p.tail true (Ioi c.start) + p.base true c.start := by
  rw [sub_eq_iff_eq_add, add_comm, symbol_split, baseline, ite_eq_left hc]
  exact funext fun _ => funext fun _ => (p.tail_partition ..).symm

lemma symbol_zero_left (hc : c.coarse) (η) : c.symbol p 0 η = 1 := by
  have h := congrFun (congrFun (c.symbol_complement p hc) 0) η
  simp [Patch.tail, Patch.layer, Patch.base, Patch.window, Patch.μ_zero] at h
  exact (sub_eq_zero.mp h).symm

/-! ## The bilinear operator -/

section
variable (m m' : V n → V n → ℂ) (a : Arr (Λ n))

lemma bilOp_eq :
    bilOp m a = scalarK (fun k l => a (k-l) * m (freq (k-l)) (freq l)) := rfl

lemma mat_bilOp (k l) : mat (bilOp m a) k l = a (k-l) * m (freq (k-l)) (freq l) :=
  mat_scalarK _ k l

lemma byRows_bilOp (w) : ByRows w (bilOp m a) :=
  (produces_scalarK _).byRows

lemma bilOp_one : bilOp 1 a = convOp a := by simp [bilOp_eq, convOp_eq]

lemma bilOp_add : bilOp (m + m') a = bilOp m a + bilOp m' a := by
  simp only [bilOp_eq, ← map_add, Pi.add_apply, mul_add]; rfl

lemma bilOp_sub : bilOp (m - m') a = bilOp m a - bilOp m' a := by
  simp only [bilOp_eq, ← map_sub, Pi.sub_apply, mul_sub]; rfl

lemma bilOp_zero : bilOp 0 a = 0 := by simpa using bilOp_sub 0 0 a

lemma bilOp_sum {ι : Type*} (s : Finset ι) (m : ι → V n → V n → ℂ) :
    bilOp (∑ i ∈ s, m i) a = ∑ i ∈ s, bilOp (m i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bilOp_zero]
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, bilOp_add, ih]

lemma bilOp_sep (f g : V n → ℂ) :
    bilOp (fun ξ η => f ξ * g η) a =
    convOp (diagOp (fun k => f (freq k)) a) ∘ₗ diagOp (fun k => g (freq k)) := by
  rw [bilOp_eq, convOp_eq, scalarK_comp_diagOp]
  apply congrArg scalarK
  funext k l
  rw [diagOp_apply, ← mul_assoc, mul_comm (a _)]

end

end ParaCfg

namespace Bilinear

def bite (ξ : V n) := brk ξ ^ (-((n:ℝ)+1))
def shell (ξ η : V n) := bite ξ + bite η

lemma bite_nn (ξ : V n) : 0 ≤ bite ξ := Real.rpow_nonneg (brk_nonneg _) _
lemma shell_nn (ξ η : V n) : 0 ≤ shell ξ η := add_nonneg (bite_nn _) (bite_nn _)

private lemma bite_row {ι : Type} {g : ι → Λ n} (hg : Function.Injective g) (s : Finset ι) :
    ∑ j ∈ s, bite (freq (g j)) ^ 2 ≤ embedC n (n+1) ^ 2 := by
  have h := ball_one_sob (show (n:ℝ)/2 < n+1 by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [← sob_neg] at h
  simpa only [Finset.sum_map, sob_apply, Pi.one_apply, norm_one, mul_one] using!
    h.bound (s.map ⟨g, hg⟩)

variable {a : Arr (Λ n)} {r s t A : ℝ}

private lemma bite_schur (ha : Ball (sob r) a A) {g : Λ n → Λ n → Λ n}
    (hg : ∀ i, Function.Injective (g i)) :
    Schur (fun i j => bite (freq (g i j)) * (sob r (i-j) * ‖a (i-j)‖)) (embedC n (n+1) * A) := by
  refine (Schur.of_factor
    (fun i j => mul_nonneg (bite_nn (freq (g i j)))
      (mul_nonneg ((sob r).nonneg (i-j)) (norm_nonneg (a (i-j)))))
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (fun _ _ => (mul_pow ..).le)
    (sq_nonneg _) (sq_nonneg A) (fun i => bite_row (hg i)) (fun j u => ?_)).mono ?_
  · simpa only [Finset.sum_map] using! ha.bound (u.map ⟨(· - j), sub_left_injective⟩)
  · rw [Real.sqrt_sq (embedC_nonneg ..), Real.sqrt_sq ha.nonneg]

lemma shell_schur (ha : Ball (sob r) a A) :
    Schur (fun i j => shell (freq (i-j)) (freq j) * (sob r (i-j) * ‖a (i-j)‖))
      (2 * embedC n (n+1) * A) := by
  simp only [shell, two_mul, add_mul]
  exact (bite_schur ha (fun _ => sub_right_injective)).add
    (bite_schur ha (fun _ => Function.injective_id))

variable {ι : Type*} {m m' : ι → V n → V n → ℂ} {fee : ι → ℝ}

structure Good (r s t : ℝ) (m : ι → V n → V n → ℂ) (fee : ι → ℝ) : Prop where
  nonneg (i : ι) : 0 ≤ fee i
  estimate (i : Hy ι) (ξ η : Hy (V n)) :
    ‖m i ξ η‖ ≲ fee i * (shell ξ η * brk ξ ^ r * brk η ^ s * brk (ξ+η) ^ (-t))

namespace Good

private lemma unif₃ {I J K : Type*} {f g : I → J → K → ℝ} (hg : ∀ i j k, 0 ≤ g i j k)
    (h : ∀ (i : Hy I) (j : Hy J) (k : Hy K), f i j k ≲ g i j k) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j k, f i j k ≤ C * g i j k := by
  simpa only [Prod.forall] using unif₂ (f := fun i (x : J × K) => f i x.1 x.2)
    (g := fun i x => g i x.1 x.2) (fun _ _ => hg ..) (fun _ _ => h ..)
lemma coeff (h : Good r s t m fee) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ξ η,
      brk (ξ+η) ^ t * ‖m i ξ η‖ ≤ C * (fee i * (shell ξ η * brk ξ ^ r * brk η ^ s)) := by
  refine unif₃ (fun i _ _ => mul_nonneg (h.nonneg i) (mul_nonneg (mul_nonneg (shell_nn ..)
    (Real.rpow_nonneg (brk_nonneg _) _)) (Real.rpow_nonneg (brk_nonneg _) _))) ?_
  intro i ξ η
  ugrow [bp (ξ + η), h.estimate i ξ η]

lemma bd (h : Good r s t m fee) :
    ∃ C : ℝ, 0 < C ∧ ∀ i {a A}, Ball (sob r) a A →
      Bd (sob s) (sob t) (bilOp (m i) a) (C * fee i * A) := by
  obtain ⟨C, hC, hh⟩ := h.coeff
  refine ⟨C * (2 * embedC n (n+1)) + 1, by have := embedC_nonneg n (n+1); positivity,
    fun i a A ha => ?_⟩
  refine (Bd.of_schur (byRows_bilOp ..)
    ((shell_schur ha).mul (mul_nonneg hC.le (h.nonneg i))) (fun k l => ?_)).mono ?_
  · have hm := hh i (freq (k-l)) (freq l)
    rw [← freq_add, sub_add_cancel] at hm
    rw [mat_bilOp, norm_mul, mul_left_comm]
    simp only [sob_apply]
    exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_eq (by ring)
  · rw [add_mul, add_mul, one_mul]
    exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right (mul_nonneg (h.nonneg i) ha.nonneg))

lemma add (h : Good r s t m fee) (h' : Good r s t m' fee) : Good r s t (m+m') fee :=
  ⟨h.nonneg, fun i ξ η => (h.estimate i ξ η).zadd (h'.estimate i ξ η)⟩

lemma sub (h : Good r s t m fee) (h' : Good r s t m' fee) : Good r s t (m-m') fee :=
  ⟨h.nonneg, fun i ξ η => (h.estimate i ξ η).zsub (h'.estimate i ξ η)⟩

lemma comp (h : Good r s t m fee) {κ : Type*} (f : κ → ι) {g : κ → ℝ}
    (hg : ∀ k, fee (f k) ≤ g k) : Good r s t (fun k => m (f k)) g :=
  ⟨fun k => (h.nonneg _).trans (hg k), fun _ ξ η =>
    (h.estimate _ ξ η).trans (.mul (.of_le (.of_forall (h.nonneg _)) (.of_forall (hg _))) .rfl)⟩

end Good

section
variable {ξ η : Hy (V n)}

lemma triangle : brk (ξ+η) ≲ brk ξ + brk η :=
  .of_le (.of_forall (brk_nonneg _)) (.of_forall (brk_add_le ..))

lemma sum_left (h : brk η ≲ brk ξ) : brk (ξ+η) ≲ brk ξ :=
  triangle.trans (.add .rfl h)

lemma sum_right (h : brk ξ ≲ brk η) : brk (ξ+η) ≲ brk η :=
  triangle.trans (h.add .rfl)

lemma split (ξ η : Hy (V n)) :
    brk (ξ+η) ≐ brk η ∨ (brk (ξ+η) ≲ brk ξ ∧ brk η ≲ brk ξ) := by
  rcases bound_total (brk η) (brk ξ) with h|h
  · exact .inr ⟨sum_left h, h⟩
  have ht : brk η ≲ brk (ξ+η) + brk ξ := by
    simpa only [brk_neg, ← sub_eq_add_neg, add_sub_cancel_left] using
      triangle (ξ := ξ+η) (η := -ξ)
  rcases bound_total (brk (ξ+η)) (brk ξ) with g|g
  · exact .inr ⟨g, ht.trans (g.add .rfl)⟩
  · exact .inl ⟨sum_right h, ht.trans (.add .rfl g)⟩

lemma peetre (ξ η : Hy (V n)) (s : ℝ) :
    brk (ξ+η) ^ s ≲ brk ξ ^ |s| * brk η ^ s := by
  refine Bound.of_at ((2:ℝ) ^ |s|) (.of_forall ?_)
  intro
  have h := brk_rpow_le (ξ+η) η s
  rw [add_sub_cancel_right, Real.mul_rpow (by norm_num) (brk_nonneg _), mul_assoc] at h
  rw [abs_of_nonneg (Real.rpow_nonneg (brk_nonneg _) _)]
  exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

lemma shell_left (ξ η : Hy (V n)) : brk ξ ^ (-((n:ℝ)+1)) ≲ shell ξ η :=
  .of_le (.of_forall (bite_nn _)) (.of_forall (le_add_of_nonneg_right (bite_nn _)))

lemma shell_right (ξ η : Hy (V n)) : brk η ^ (-((n:ℝ)+1)) ≲ shell ξ η :=
  .of_le (.of_forall (bite_nn _)) (.of_forall (le_add_of_nonneg_left (bite_nn _)))

end

lemma if_bound {P : Hy Prop} [∀ [UIdx], Decidable P] {z : Hy ℂ} {R : Hy ℝ}
    (h : Ev P → ‖z‖ ≲ R) : ‖if P then z else 0‖ ≲ R := by
  by_cases hp : Ev P
  · exact (Bound.of_ev_eq (hp.mono fun hh => congrArg norm (ite_eq_left hh))).trans (h hp)
  · refine (Bound.of_ev_eq ?_).trans Bound.zero
    filter_upwards [ev_not.mpr hp] with i hi
    rw [ite_eq_right hi, norm_zero]

/-- The same criterion gives a tame estimate, by splitting the symbol
according to the larger frequency. -/
lemma Good.tame (h : Good r s t m fee) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ i {a u A A' B B'},
      Ball (sob r) a A → Ball (sob (r+d)) a A' → Ball (sob s) u B → Ball (sob (s+d)) u B' →
      Ball (sob (t+d)) (bilOp (m i) a u) (C * fee i * (A * B' + A' * B)) := by
  let l i ξ η := if brk ξ ≤ brk η then m i ξ η else 0
  let k i ξ η := if brk η < brk ξ then m i ξ η else 0
  have hm (i) : m i = l i + k i := by
    funext ξ η
    rcases le_or_gt (brk ξ) (brk η) with he|he
    · simp [l, k, he, not_lt.mpr he]
    · simp [l, k, he, not_le.mpr he]
  have gl : Good r (s+d) (t+d) l fee := by
    refine ⟨h.nonneg, fun i ξ η => if_bound fun he => ?_⟩
    have ht := sum_right (.of_le (.of_forall (brk_nonneg _)) he)
    ugrow [h.estimate i ξ η, bp η, bp (ξ+η), powle (bp _) (bp _) ht hd]
  have gk : Good (r+d) s (t+d) k fee := by
    refine ⟨h.nonneg, fun i ξ η => if_bound fun he => ?_⟩
    have ht := sum_left (.of_le (.of_forall (brk_nonneg _)) (he.mono fun hh => hh.le))
    ugrow [h.estimate i ξ η, bp ξ, bp (ξ+η), powle (bp _) (bp _) ht hd]
  obtain ⟨C, hC, hl⟩ := gl.bd
  obtain ⟨D, hD, hk⟩ := gk.bd
  refine ⟨max C D, lt_max_of_lt_left hC, fun i a u A A' B B' ha ha' hb hb' => ?_⟩
  rw [hm, bilOp_add, LinearMap.add_apply, mul_add, ← mul_assoc _ A, ← mul_assoc _ A']
  refine (((hl i ha).ap hb').add ((hk i ha').ap hb)).mono ?_
  have high (A B C D : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hcd : C ≤ D) :
      C * fee i * A * B ≤ D * fee i * A * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcd (h.nonneg i)) ha) hb
  exact add_le_add (high _ _ _ _ ha.nonneg hb'.nonneg (le_max_left ..))
    (high _ _ _ _ ha'.nonneg hb.nonneg (le_max_right ..))

/-! ## Positive order gains

Near (I ~ J), spend coefficient regularity up to r−n−1 to get as much
power of J as possible; far, spend the minimum needed to cover the fee.
-/

lemma good_gain {w : ℝ}
    (hn : ∀ i, 0 ≤ fee i)
    (hi : ∀ (i : Hy ι) (ξ η : Hy (V n)),
      ‖m i ξ η‖ ≲ fee i * brk ξ ^ (r-n-1) * brk η ^ (s-t))
    (lo : ∀ (i : Hy ι) (ξ η : Hy (V n)),
      ‖m i ξ η‖ ≲ fee i * brk ξ ^ w)
    (ht : 0 ≤ t) (ht' : t+w ≤ r) (hs : t+w-s ≤ r-n-1) :
    Good r s t m fee := by
  refine ⟨hn, fun i ξ η => ?_⟩
  rcases split ξ η with h | ⟨h, g⟩
  · ugrow [bp ξ, bp η, bp (ξ+η), hi i ξ η,
           poweq (bp _) (bp _) h t, shell_left ξ η]
  · ugrow [bp ξ, bp η, bp (ξ+η), lo i ξ η,
           powle (bp _) (bp _) h ht,
           powle (bp _) (bp _) g (sub_nonneg.mpr ht'),
           powinc (bp η) (bone η) hs, shell_right ξ η]

end Bilinear

open Bilinear

namespace Patch

variable (p : Patch n) {r s t σ : ℝ}

def error (k : ℕ) := p.tail true (Ioi k) + p.base true k

lemma scale_nonneg (k) (s : ℝ) : 0 ≤ dyad k ^ s := Real.rpow_nonneg (dyad_pos _).le _

lemma price_error (k : Hy ℕ) (ξ η : Hy (V n)) (hσ : 0 ≤ σ)
    {a b : ℝ} (ha : σ ≤ 0.8*a) (hb : σ-0.8*a ≤ b) :
    ‖p.error k ξ η‖ ≲ dyad k ^ (-σ) * brk ξ ^ a * brk η ^ b := by
  have hn : 0 ≤ a := by linarith
  simp only [error, Pi.add_apply]
  refine Bound.trans (.zadd (p.tail_price (Ioi k) k ξ η (err := true) (a := a) hn
    (σ := σ) (.of_forall fun j hj => Real.rpow_le_rpow (dyad_pos _).le
      (dyad_mono (mem_Ioi.mp hj).le) hσ)) ?_) (.mul .rfl (powinc (bp η) (bone η) hb))
  convert p.base_price k ξ η (err := true) (a := a) hn (sub_nonpos.mpr ha) using 1
  rw [show -0.8*a-(σ-0.8*a) = -σ by ring]

lemma good_error (h : ParaGain n r s t σ) :
    Good r s t p.error (fun k => dyad k ^ (-σ)) := by
  rcases h with ⟨hr, hσ, hσ', ht, ht', hs⟩
  refine good_gain (w := 1.25*σ) (fun _ => scale_nonneg ..)
    (fun k ξ η => p.price_error k ξ η hσ (by linarith only [hr, hσ']) (by linarith only [hs])) ?_ ht
    (by linarith only [ht', hσ]) (by linarith only [hs, hr, hσ'])
  intro k ξ η
  have e : σ ≤ 0.8 * (1.25*σ) := le_of_eq (by ring)
  simpa using p.price_error k ξ η hσ e (sub_nonpos.mpr e)

/-! ## Paraproduct bounds -/

lemma good_tail {ι : Type*} (S : ι → Set ℕ) (j : ι → ℕ)
    (hS : ∀ i k, k ∈ S i → dyad (j i) ^ σ ≤ dyad k ^ σ)
    (hr : n+3 ≤ r) (hs : t+σ ≤ s) :
    Good r s t (fun i => p.tail false (S i)) (fun i => dyad (j i) ^ (-σ)) := by
  refine ⟨fun _ => scale_nonneg .., fun i ξ η => ?_⟩
  have bound (a : ℝ) (ha : a ≤ 0) :=
    p.tail_price (S i) (j i) ξ η (err := false) (a := a) ha (.of_forall (hS i))
  have gain := powinc (bp η) (bone η) hs
  have slip := powinc (bp ξ) (bone ξ) (show (n:ℝ)+1 ≤ r by linarith)
  rcases Bilinear.split ξ η with h | ⟨-, g⟩
  · ugrow [bp ξ, bp η, bp (ξ+η), gain, slip, bound 0 le_rfl, shell_left ξ η,
           poweq (bp _) (bp _) h t]
  · ugrow [bp ξ, bp η, bp (ξ+η), gain, slip, peetre ξ η t, shell_left ξ η,
           bound (-(5*|t|)) (by exact neg_nonpos.mpr (by positivity)),
           powle (bp _) (bp _) g (by positivity : 0 ≤ 4*|t|)]

lemma good_tail_all (hr : n+3 ≤ r) (s : ℝ) :
    Good r s s (p.tail false) (fun _ => 1) := by
  simpa using p.good_tail id (fun _ => 0) (σ := 0) (by simp) hr (by simp : s+0 ≤ s)

lemma good_tail_small (hr : n+3 ≤ r) (s : ℝ) :
    Good r s (s-1) (fun k => p.tail false (Ioi k)) (fun k => (dyad k)⁻¹) := by
  simpa [Real.rpow_neg (dyad_pos _).le] using p.good_tail Ioi id (σ := 1) (fun _ _ hk => Real.rpow_le_rpow
    (dyad_pos _).le (dyad_mono (mem_Ioi.mp hk).le) zero_le_one) hr
    (by simp : s-1+1 ≤ s)

lemma good_base (hr : n+3 ≤ r) {u : ℝ} (hu : 0 ≤ u) (hs : t+ -u ≤ s) :
    Good r s t (p.base false) (fun k => dyad k ^ (u + |t|)) := by
  refine ⟨fun _ => scale_nonneg .., fun k ξ η => ?_⟩
  ugrow [dp k, bp ξ, bp η, bp (ξ+η), shell_left ξ η, peetre ξ η t,
         powinc (bp η) (bone η) hs,
         powinc (bp ξ) (bone ξ) (show (n:ℝ)+1 ≤ r by linarith),
         p.base_price k ξ η (err := false) (a := -|t|)
           (neg_nonpos.mpr (abs_nonneg _)) (neg_nonpos.mpr hu),
         powinc (dp k) (done' k) (show 0.8*|t| ≤ |t| by linarith [abs_nonneg t])]

lemma good_baseline (hr : n+3 ≤ r) {u : ℝ} (hu : 0 ≤ u) (hs : t+ -u ≤ s) :
    Good r s t (fun c => baseline c p) (fun c => c.scale ^ (u + |t|)) := by
  refine ⟨fun _ => scale_nonneg .., fun c ξ η => ?_⟩
  simp only [baseline, ite_apply, Pi.zero_apply]
  exact if_bound fun _ => (p.good_base hr hu hs).estimate c.start ξ η

lemma good_symbol (hr : n+3 ≤ r) (s : ℝ) :
    Good r s s (fun c => symbol c p) (fun c => c.scale ^ |s|) := by
  simp only [symbol_split]
  exact Good.add
    ((p.good_tail_all hr s).comp (fun c : ParaCfg n => Ioi c.start) fun c =>
      Real.one_le_rpow c.one_le_scale (abs_nonneg _))
    (by simpa using p.good_baseline hr (u := 0) le_rfl (by simp : s+ -0 ≤ s))

/-- Low end (symbol minus reference): smoothing to all orders,
at polynomial cost. -/
lemma good_low_end (hr : n+3 ≤ r) {u : ℝ} (hu : 0 ≤ u) (hs : t+ -u ≤ s) :
    Good r s t (fun c => symbol c p - p.tail false univ) (fun c => c.scale ^ (u + |t|)) := by
  have eq (c : ParaCfg n) :
      c.symbol p - p.tail false univ = c.baseline p - p.tail false (Iic c.start) := by
    rw [symbol_split, ← tail_split p false c.start, add_sub_add_left_eq_sub]
  simp only [eq]
  refine (p.good_baseline hr hu hs).sub ?_
  refine (p.good_tail Iic id ?_ hr hs).comp start (fun c =>
    Real.rpow_le_rpow_of_exponent_le c.one_le_scale (by linarith [abs_nonneg t]))
  exact fun _ _ h => Real.rpow_le_rpow_of_nonpos (dyad_pos _) (dyad_mono h) (neg_nonpos.mpr hu)

def changeLoss (s t : ℝ) : ℕ := ⌈max 0 (t-s) + |t|⌉₊

lemma good_change (hr : n+3 ≤ r) (s t : ℝ) :
    Good r s t (fun c : ParaCfg n × ParaCfg n => c.1.symbol p - c.2.symbol p)
      (fun c => (c.1.scale + c.2.scale) ^ changeLoss s t) := by
  let u := max 0 (t-s)
  have hs : t+ -u ≤ s := by unfold u; linarith [le_max_right (0:ℝ) (t-s)]
  have h := p.good_low_end hr (le_max_left ..) hs
  have le (c : ParaCfg n) (x : ℝ) (hx : c.scale ≤ x) : c.scale ^ (u + |t|) ≤ x ^ changeLoss s t := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le c.one_le_scale (Nat.le_ceil _)).trans
      (Real.rpow_le_rpow c.scale_pos.le hx (by positivity))
  simpa only [Pi.sub_def, sub_sub_sub_cancel_right] using
    (h.comp Prod.fst fun c => le c.1 (c.1.scale + c.2.scale) (by linarith [c.2.scale_pos])).sub
      (h.comp Prod.snd fun c => le c.2 _ (by linarith [c.1.scale_pos]))

end Patch

/-! ## Locality

On each patch the partial sums have exact locality from the sampling
property of the low-pass multipliers. Pass to the weak limit.
-/

section

open ParaLocal

variable {a u : Arr (Λ n)} {O U : Set (V n)} {r s : ℝ}

lemma Rapid.conv (ha : Rapid a) (hu : Rapid u) : Rapid (convOp a u) := by
  rw [← analyze_synth ha.summable, ← mulOp_eq]
  exact fun s => (maps_mulOp_sob (tper_synth _)
    (ha.smooth.of_le (WithTop.coe_le_coe.mpr le_top)) (Nat.le_ceil |s|)).ap (hu _)

lemma Rapid.product (ha : Rapid a) (hu : Rapid u) :
    synth (convOp a u) = synth a * synth u := by
  nth_rw 1 [← analyze_synth ha.summable]
  rw [← mulOp_eq]
  exact (hu _).synth_mulOp (lt_add_one _) (tper_synth _)
    (ha.smooth.of_le (WithTop.coe_le_coe.mpr le_top)) (Nat.le_ceil _)

namespace Patch

variable (p : Patch n)

lemma bil_layer (a u) (k) :
    bilOp (p.layer false k) a u = convOp (p.low (slow k) a) (p.band k u) :=
  DFunLike.congr_fun (bilOp_sep a (p.μ (slow k)) (p.δ k)) u

lemma bil_base (a u) (k) :
    bilOp (p.base false k) a u = convOp (p.low (slow k) a) (p.low k u) :=
  DFunLike.congr_fun (bilOp_sep a (p.μ (slow k)) (p.μ k)) u

lemma tendsto_tail (start ξ η) :
    Tendsto (fun N => p.tail false (Finset.Ioc start N) ξ η) atTop
      (𝓝 (p.tail false (Ioi start) ξ η)) := by
  refine ((p.hasSum_tail ..).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
  simp only [Function.comp_apply, indicator, mem_Ioi, ← Finset.sum_filter,
             tail_finite, Finset.sum_apply]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext
  simp [and_comm]

lemma weak_tail (hr : n+3 ≤ r) (ha : Fits (sob r) a) (hu : Fits (sob s) u) (start) :
    WeakAt s (fun N => ∑ k ∈ Finset.Ioc start N, convOp (p.low (slow k) a) (p.band k u))
      atTop (bilOp (p.tail false (Ioi start)) a u) := by
  simp only [← bil_layer, ← LinearMap.sum_apply _ _ u, ← bilOp_sum, ← tail_finite]
  obtain ⟨_, _, h⟩ := (p.good_tail_all hr s).bd
  refine ⟨tendsto_apply_entries (.of_forall fun _ => h _ ha.self) (byRows_bilOp ..) ?_ .const hu,
    _, .of_forall fun _ => (h _ ha.self).ap hu.self⟩
  simp only [mat_bilOp]
  exact fun _ _ => (p.tendsto_tail ..).const_mul _

lemma gone_bil (c : ParaCfg n) (hO : TorOpen O)
    (hc : ∀ x ∈ U, x ∈ tsupport p.χ → p.cone x (1/8) ⊆ O)
    (hr : n+3 ≤ r) (ha : Fits (sob r) a) (hd : Distr u) (hg : Gone O a ∨ Gone O u) :
    Gone U (p.weight (bilOp (c.symbol p) a u)) := by
  rw [symbol_split, bilOp_add, LinearMap.add_apply, map_add]
  apply Gone.add
  · obtain ⟨s, hu⟩ := hd
    refine ((p.weak_tail hr ha hu _).map (p.weight_maps _)).gone (.of_forall fun N => ?_)
    rw [map_sum]
    refine Gone.sum fun k _ => ?_
    have l := p.rapid_low (slow k) ha.distr
    have b := p.rapid_band k hu.distr
    refine p.gone_weight (l.conv b) fun x hx hx' => ?_
    rw [l.product b, Pi.mul_apply]
    rcases hg with h|h
    · simp [(p.low_vanish hO h (hc x hx hx') _).self_of_nhds]
    · simp [(p.band_vanish hO h (hc x hx hx') _).self_of_nhds]
  · unfold baseline
    split
    · rw [bil_base]
      have l := p.rapid_low (slow c.start) ha.distr
      have b := p.rapid_low c.start hd
      refine p.gone_weight (l.conv b) fun x hx hx' => ?_
      rw [l.product b, Pi.mul_apply]
      rcases hg with h|h <;> simp [(p.low_vanish hO h (hc x hx hx') _).self_of_nhds]
    · rw [bilOp_zero, LinearMap.zero_apply, map_zero]
      exact Gone.zero

end Patch
end

/-! ## Glue -/

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

namespace Stencil

variable (st : Stencil n) {I J : Type}

section
variable (m m' : Patch n → V n → V n → ℂ)

/-- A patchwise bilinear Fourier multiplier, glued. -/
def bop (a : Arr (Λ n)) :=
  st.glue fun p => bilOp (m p) a

lemma bop_one (a) : st.bop 1 a = convOp a := by
  simp only [bop, Pi.one_apply, bilOp_one, glue_const]

lemma bop_sub (a) : st.bop (m - m') a = st.bop m a - st.bop m' a := by
  simp only [bop, Pi.sub_apply, bilOp_sub, ← map_sub]
  rfl

variable [Fintype I]

def mbop (a : V n → Matrix J I ℂ) :=
  block fun j i => st.bop m (analyze fun x => a x j i)

lemma entry_mbop (a : V n → Matrix J I ℂ) (j i) :
    entry (st.mbop m a) j i = st.bop m (analyze fun x => a x j i) := by
  rw [mbop, entry_block]

lemma mbop_one (a : V n → Matrix J I ℂ) : st.mbop 1 a = vmulOp a := by
  refine entry_ext fun j i => ?_
  rw [entry_mbop, bop_one, entry_vmulOp, mulOp_eq]

lemma mbop_sub (a : V n → Matrix J I ℂ) :
    st.mbop (m - m') a = st.mbop m a - st.mbop m' a := by
  refine entry_ext fun j i => ?_
  rw [entry_sub, entry_mbop, entry_mbop, entry_mbop, bop_sub]

end

variable {ι : Type*} {m : Patch n → ι → V n → V n → ℂ}
  {fee : ι → ℝ} {r s t : ℝ}

lemma bd_bop (h : ∀ p, Good r s t (m p) fee) :
    ∃ C : ℝ, 0 < C ∧ ∀ i {a A}, Ball (sob r) a A →
      Bd (sob s) (sob t) (st.bop (fun p => m p i) a) (C * fee i * A) := by
  choose c hc hb using fun p => (h p).bd
  obtain ⟨C, hC, hg⟩ := st.bd_glue t hc
  refine ⟨C, hC, fun i a A ha => ?_⟩
  rw [mul_assoc]
  exact hg fun j => by rw [← mul_assoc]; exact hb _ i ha

lemma tame_bop (h : ∀ p, Good r s t (m p) fee) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ i {a u A A' B B'},
      Ball (sob r) a A → Ball (sob (r+d)) a A' → Ball (sob s) u B → Ball (sob (s+d)) u B' →
      Ball (sob (t+d)) (st.bop (fun p => m p i) a u) (C * fee i * (A * B' + A' * B)) := by
  choose c hc hb using fun p => (h p).tame hd
  obtain ⟨C, hC, hg⟩ := st.ball_blend (t+d) hc
  refine ⟨C, hC, fun i a u A A' B B' ha ha' hu hu' => ?_⟩
  rw [mul_assoc, bop, glue_apply]
  exact hg fun j => by rw [← mul_assoc]; exact hb _ i ha ha' hu hu'

include st in
lemma fee_nn (h : ∀ p, Good r s t (m p) fee) (i) : 0 ≤ fee i := by
  obtain ⟨j⟩ := st.patch_exists
  exact (h (st.patch j)).nonneg _

lemma bd_mbop (h : ∀ p, Good r s t (m p) fee) (I J : Type) [Fintype I] [Fintype J] :
    ∃ C : ℝ, 0 < C ∧ ∀ i {a : V n → Matrix J I ℂ} {A}, TorBall (sob r) a A →
      Bd (vsob s) (vsob t) (st.mbop (fun p => m p i) a) (C * fee i * A) := by
  obtain ⟨C, hC, hb⟩ := st.bd_bop h
  refine ⟨Fintype.card J * Fintype.card I * C * 2 + 1, by positivity, fun i a A ha => ?_⟩
  refine (Bd.of_entry' (c := C * fee i * (2*A)) (fun j l => ?_)).mono ?_
  · rw [entry_mbop]
    exact hb i (ha.mat_apply j l).analyze_ball
  · rw [add_mul, add_mul, one_mul]
    exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right (mul_nonneg (st.fee_nn h i) ha.nonneg))

lemma tame_mbop (h : ∀ p, Good r s t (m p) fee) {d : ℝ} (hd : 0 ≤ d)
    (I J : Type) [Fintype I] [Fintype J] :
    ∃ C : ℝ, 0 < C ∧ ∀ i {a : V n → Matrix J I ℂ} {u A A' B B'},
      TorBall (sob r) a A → TorBall (sob (r+d)) a A' →
      Ball (vsob s) u B → Ball (vsob (s+d)) u B' →
      Ball (vsob (t+d)) (st.mbop (fun p => m p i) a u) (C * fee i * (A * B' + A' * B)) := by
  obtain ⟨C, hC, hb⟩ := st.tame_bop h hd
  refine ⟨Fintype.card J * Fintype.card I * C * 2 + 1, by positivity,
          fun i a u A A' B B' ha ha' hu hu' => ?_⟩
  refine (Ball.of_pr' (r := ∑ _ : I, C * fee i * (2*A*B' + 2*A'*B)) (fun j => ?_)).mono ?_
  · rw [pr_eq_sum_entry]
    refine Ball.sum (fun l _ => ?_)
    rw [entry_mbop]
    exact hb i (ha.mat_apply j l).analyze_ball (ha'.mat_apply j l).analyze_ball (hu.pr l) (hu'.pr l)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [add_mul _ 1, add_mul _ (1 * fee i), one_mul]
    exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right (mul_nonneg (st.fee_nn h i)
      (add_nonneg (mul_nonneg ha.nonneg hu'.nonneg) (mul_nonneg ha'.nonneg hu.nonneg))))

end Stencil

namespace ParaCfg

lemma pconv_bop (c : ParaCfg n) (a) : c.pconv a = c.stencil.bop c.symbol a :=
  c.pconv_eq _

lemma pmul_mbop (c : ParaCfg n) {I J : Type} [Fintype I] (a : V n → Matrix J I ℂ) :
    c.pmul a = c.stencil.mbop c.symbol a := by
  simp only [pmul_eq, Stencil.mbop, spmul, LinearMap.comp_apply, pconv_bop]

lemma tail_sym (c : ParaCfg n) (hc : c.coarse = false) :
    c.symbol = fun p => p.tail false (Ioi c.start) :=
  funext fun p => c.symbol_tail p hc

lemma err_sym (c : ParaCfg n) (hc : c.coarse) :
    1 - c.symbol = fun p => p.error c.start :=
  funext fun p => c.symbol_complement p hc

end ParaCfg

/-! ## Main estimates -/

namespace Stencil

theorem bd_pconv' {n : ℕ} (st : Stencil n) {r : ℝ} (hr : n + 3 ≤ r) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st →
      ∀ {a A}, Ball (sob r) a A →
      Bd (sob s) (sob s) (c.pconv a) (C * c.scale ^ |s| * A) := by
  obtain ⟨C, hC, h⟩ := st.bd_bop (fun p => p.good_symbol hr s)
  refine ⟨C, hC, fun c he a A ha => ?_⟩
  rw [pconv_bop, he]
  exact h c ha

theorem bd_tail_pconv' {n : ℕ} (st : Stencil n) {r : ℝ} (hr : n + 3 ≤ r) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st → c.coarse = false →
      ∀ {a A}, Ball (sob r) a A →
      Bd (sob s) (sob (s - 1)) (c.pconv a) (C * c.scale⁻¹ * A) := by
  obtain ⟨C, hC, h⟩ := st.bd_bop (fun p => p.good_tail_small hr s)
  refine ⟨C, hC, fun c he hc a A ha => ?_⟩
  rw [pconv_bop, he, c.tail_sym hc]
  exact h c.start ha

theorem bd_sub_pconv' {n : ℕ} (st : Stencil n) {r s t σ : ℝ} (hg : ParaGain n r s t σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st → c.coarse →
      ∀ {a A}, Ball (sob r) a A →
      Bd (sob s) (sob t) (convOp a - c.pconv a) (C * c.scale ^ (-σ) * A) := by
  obtain ⟨C, hC, h⟩ := st.bd_bop (fun p => p.good_error hg)
  refine ⟨C, hC, fun c he hc a A ha => ?_⟩
  rw [pconv_bop, he, ← st.bop_one, ← bop_sub, c.err_sym hc]
  exact h c.start ha

theorem bd_pmul' {n : ℕ} (st : Stencil n) {r : ℝ} (hr : n + 3 ≤ r) (s : ℝ)
    (I J : Type) [Fintype I] [Fintype J] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st →
      ∀ {a : V n → Matrix J I ℂ} {A}, TorBall (sob r) a A →
      Bd (vsob s) (vsob s) (c.pmul a) (C * c.scale ^ |s| * A) := by
  obtain ⟨C, hC, h⟩ := st.bd_mbop (fun p => p.good_symbol hr s) I J
  refine ⟨C, hC, fun c he a A ha => ?_⟩
  rw [pmul_mbop, he]
  exact h c ha

theorem bd_tail_pmul' {n : ℕ} (st : Stencil n) {r : ℝ} (hr : n + 3 ≤ r) (s : ℝ)
    (I J : Type) [Fintype I] [Fintype J] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st → c.coarse = false →
      ∀ {a : V n → Matrix J I ℂ} {A}, TorBall (sob r) a A →
      Bd (vsob s) (vsob (s - 1)) (c.pmul a) (C * c.scale⁻¹ * A) := by
  obtain ⟨C, hC, h⟩ := st.bd_mbop (fun p => p.good_tail_small hr s) I J
  refine ⟨C, hC, fun c he hc a A ha => ?_⟩
  rw [pmul_mbop, he, c.tail_sym hc]
  exact h c.start ha

theorem bd_sub_pmul' {n : ℕ} (st : Stencil n) {r s t σ : ℝ} (hg : ParaGain n r s t σ)
    (I J : Type) [Fintype I] [Fintype J] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st → c.coarse →
      ∀ {a : V n → Matrix J I ℂ} {A}, TorBall (sob r) a A →
      Bd (vsob s) (vsob t) (vmulOp a - c.pmul a) (C * c.scale ^ (-σ) * A) := by
  obtain ⟨C, hC, h⟩ := st.bd_mbop (fun p => p.good_error hg) I J
  refine ⟨C, hC, fun c he hc a A ha => ?_⟩
  rw [pmul_mbop, he, ← st.mbop_one, ← mbop_sub, c.err_sym hc]
  exact h c.start ha

theorem bd_change_pmul' {n : ℕ} (st : Stencil n) {r : ℝ} (hr : n + 3 ≤ r) (s t : ℝ)
    (I J : Type) [Fintype I] [Fintype J] :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ (c d : ParaCfg n), c.stencil = st → d.stencil = st →
      ∀ {a : V n → Matrix J I ℂ} {A}, TorBall (sob r) a A →
      Bd (vsob s) (vsob t) (c.pmul a - d.pmul a) (C * (c.scale + d.scale)^p * A) := by
  obtain ⟨C, hC, h⟩ := st.bd_mbop (fun p => p.good_change hr s t) I J
  refine ⟨C, hC, Patch.changeLoss s t, fun c d he he' a A ha => ?_⟩
  rw [pmul_mbop, pmul_mbop, he, he', ← mbop_sub]
  exact h (c, d) ha

theorem tame_sub_pmul' {n : ℕ} (st : Stencil n) {r s t σ : ℝ} (hg : ParaGain n r s t σ)
    {d : ℝ} (hd : 0 ≤ d) (I J : Type) [Fintype I] [Fintype J] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st → c.coarse →
      ∀ {a : V n → Matrix J I ℂ} {A A' u B B'},
      TorBall (sob r) a A → TorBall (sob (r + d)) a A' →
      Ball (vsob s) u B → Ball (vsob (s + d)) u B' →
      Ball (vsob (t + d)) (vmulOp a u - c.pmul a u) (C * c.scale ^ (-σ) * (A * B' + A' * B)) := by
  obtain ⟨C, hC, h⟩ := st.tame_mbop (fun p => p.good_error hg) hd I J
  refine ⟨C, hC, fun c he hc a A A' u B B' ha ha' hu hu' => ?_⟩
  rw [pmul_mbop, he, ← LinearMap.sub_apply, ← st.mbop_one, ← mbop_sub, c.err_sym hc]
  exact h c.start ha ha' hu hu'

end Stencil

namespace ParaCfg

theorem gone_pconv' {n : ℕ} (c : ParaCfg n) {O U : Set (V n)} (h : c.stencil.Samples O U)
    {r : ℝ} (hr : n + 3 ≤ r) {a u : Arr (Λ n)}
    (ha : Fits (sob r) a) (hu : Distr u) (hg : Gone O a ∨ Gone O u) :
    Gone U (c.pconv a u) := by
  rw [pconv_eq, Stencil.glue_apply, Stencil.blend_eq]
  refine Gone.sum fun i _ => (c.stencil.patch i).gone_bil c h.torOpen (fun x hx hx' => ?_) hr ha hu hg
  exact (Patch.cone_mono _ (by norm_num : (1:ℝ)/8 ≤ 1)).trans
    (h.sub i hx (Patch.tsupport_subset_buffer _ hx'))

end ParaCfg

namespace Stencil.Samples

theorem gone_convOp' {n : ℕ} {st : Stencil n} {O U : Set (V n)} (h : st.Samples O U)
    {r s : ℝ} (hr : n + 3 ≤ r) (hs : -(0.8 * (r - n - 1)) < s)
    {a u : Arr (Λ n)} (ha : Fits (sob r) a) (hu : Fits (sob s) u)
    (hg : Gone O a ∨ Gone O u) :
    Gone U (convOp a u) := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_between (lt_min one_pos (neg_lt_iff_pos_add.mp hs))
  rw [lt_min_iff] at hσ'
  have gain : ParaGain n r s 0 σ :=
    ⟨hr, hσ.le, hσ'.1.le, le_rfl, by linarith only [hr, hσ'.1, Nat.cast_nonneg (α := ℝ) n],
      by linarith only [hσ'.2]⟩
  let c (k) : ParaCfg n := ⟨st, k, true⟩
  have hz (k) : Gone U ((c k).pconv a u) := (c k).gone_pconv' h hr ha hu.distr hg
  obtain ⟨C, -, hb⟩ := st.bd_sub_pconv' gain
  obtain ⟨A, ha'⟩ := ha
  obtain ⟨B, hu'⟩ := hu
  have he (k) : Ball (sob 0) (convOp a u - (c k).pconv a u) (C * dyad k ^ (-σ) * A * B) :=
    (hb _ rfl rfl ha').ap hu'
  refine ⟨?_, fun hv ht => norm_le_zero_iff.mp ?_⟩
  · simpa using (he 0).fits.distr.add (hz 0).distr
  obtain ⟨D, hv'⟩ := hv.inv 0
  have ht' : Tendsto (fun k => D * (C * dyad k ^ (-σ) * A * B)) atTop (𝓝 0) := by
    simpa using (((((tendsto_rpow_neg_atTop hσ).comp tendsto_dyad).const_mul C).mul_const A
      ).mul_const B).const_mul D
  refine ge_of_tendsto' ht' fun k => ?_
  simpa only [pair_sub_right, (hz k).test hv ht, sub_zero] using hv'.pair_le (he k)

end Stencil.Samples

namespace ParaCfg

theorem entry_pmul' {n : ℕ} (c : ParaCfg n) {I J : Type} [Fintype I]
    (a : V n → Matrix J I ℂ) (j : J) (i : I) :
    entry (c.pmul a) j i = c.spmul (fun x => a x j i) := by
  rw [pmul_eq, entry_block]

private lemma entry_gone {I J : Type} [Fintype I] [Fintype J] {r A : ℝ}
    {a : V n → Matrix J I ℂ} (ha : TorBall (sob r) a A)
    {O : Set (V n)} (hO : TorOpen O) (hz : EqOn a 0 O) (j i) :
    Gone O (analyze fun x => a x j i) := by
  have hh := ha.mat_apply j i
  exact (gone_analyze_iff' hO hh.per hh.continuous).mpr (fun x hx => by simp [hz hx])

theorem vanish_pmul' {n : ℕ} (c : ParaCfg n) {O U : Set (V n)} (h : c.stencil.Samples O U)
    {r : ℝ} (hr : n + 3 ≤ r) {I J : Type} [Fintype I] [Fintype J]
    {a : V n → Matrix J I ℂ} {A} (ha : TorBall (sob r) a A)
    {u : FSeq n I} (hu : VDistr u) (hg : EqOn a 0 O ∨ Vanish O u) :
    Vanish U (c.pmul a u) := by
  intro j
  rw [pr_eq_sum_entry]
  refine Gone.sum fun i _ => ?_
  rw [entry_pmul', spmul, LinearMap.comp_apply]
  exact c.gone_pconv' h hr (ha.mat_apply j i).analyze_ball.fits (hu.pr i)
    (hg.imp (fun hz => entry_gone ha h.torOpen hz j i) (fun hz => hz i))

theorem vanish_vmulOp' {n : ℕ} {st : Stencil n} {O U : Set (V n)} (h : st.Samples O U)
    {r s : ℝ} (hr : n + 3 ≤ r) (hs : -(0.8 * (r - n - 1)) < s)
    {I J : Type} [Fintype I] [Fintype J]
    {a : V n → Matrix J I ℂ} {A} (ha : TorBall (sob r) a A)
    {u : FSeq n I} (hu : Fits (vsob s) u) (hg : EqOn a 0 O ∨ Vanish O u) :
    Vanish U (vmulOp a u) := by
  intro j
  rw [pr_eq_sum_entry]
  refine Gone.sum fun i _ => ?_
  rw [entry_vmulOp, mulOp_eq]
  exact h.gone_convOp' hr hs (ha.mat_apply j i).analyze_ball.fits (hu.pr i)
    (hg.imp (fun hz => entry_gone ha h.torOpen hz j i) (fun hz => hz i))

theorem flip_pconv' {n : ℕ} (c : ParaCfg n) (a u : Arr (Λ n)) :
    flipConj (c.pconv a u) = c.pconv (flipConj a) (flipConj u) := by
  rw [pconv_eq, pconv_eq, Stencil.glue_apply, Stencil.glue_apply, Stencil.flip_blend]
  refine congrArg _ (funext fun p => ?_)
  rw [bilOp_eq, bilOp_eq, flipConj_scalarK]
  congr 2
  funext k l
  rw [show -k - -l = -(k-l) by abel, freq_neg, freq_neg, symbol_neg]
  simp [flipConj_apply]

theorem flip_pmul' {n : ℕ} (c : ParaCfg n) {I J : Type} [Fintype I]
    (a : V n → Matrix J I ℂ) (u : FSeq n I) :
    vflipConj (c.pmul a u) = c.pmul (fun x => (a x).map conj) (vflipConj u) := by
  refine pr_ext fun j => ?_
  rw [pr_vflipConj, pmul_eq, pmul_eq, pr_block, pr_block, map_sum]
  simp only [spmul, LinearMap.comp_apply, flip_pconv', flipConj_analyze, pr_vflipConj]
  rfl

theorem spmul_const' {n : ℕ} (c : ParaCfg n) (h : c.coarse) (z : ℂ) :
    c.spmul (fun _ => z) = z • LinearMap.id := by
  rw [spmul, LinearMap.comp_apply, pconv_eq, ← c.stencil.glue_const (z • _)]
  apply congrArg _
  funext p
  change _ = diagOp (fun _ => z)
  rw [← mulOp_const, mulOp_eq, convOp_eq, bilOp_eq]
  apply congrArg _
  funext k l
  rw [analyze_const, unit_apply]
  split
  next he => rw [he, freq_zero, c.symbol_zero_left p h, mul_one]
  simp

theorem pmul_const' {n : ℕ} (c : ParaCfg n) (h : c.coarse)
    {I J : Type} [Fintype I] (M : Matrix J I ℂ) :
    c.pmul (fun _ => M) = mmulOp (fun _ => M) := by
  refine entry_ext fun j i => ?_
  rw [entry_pmul', entry_mmulOp, c.spmul_const' h]
  rfl

end ParaCfg

/-! ## Provider -/

open Stencil Stencil.Samples

theorem makeParaAPI : ParaAPI where
  gone_analyze_iff := @gone_analyze_iff'
  vanish_vanalyze_iff := @vanish_vanalyze_iff'
  gone_diff := @Gone.diff'
  vanish_diff := @Vanish.diff'
  exists_stencil_cone := @exists_stencil_cone'
  exists_stencil_eventually := @exists_stencil_eventually'
  component_bd := @component_bd'
  bd_ssmooth := @bd_ssmooth'
  bd_sub_ssmooth := @bd_sub_ssmooth'
  tendsto_ssmooth := @tendsto_ssmooth'
  tendsto_smooth := @tendsto_smooth'
  flip_ssmooth := @flip_ssmooth'
  rapid_ssmooth := @rapid_ssmooth'
  rapid_smooth := @rapid_smooth'
  support_ssmooth := @support_ssmooth'
  gone_ssmooth := @gone_ssmooth'
  pair_gone := @pair_gone'
  pair_vanish := @pair_vanish'
  bd_sextend := @bd_sextend'
  flip_sextend := @flip_sextend'
  sextend_zero := @sextend_zero'
  gone_sub_sextend := @gone_sub_sextend'
  vanish_sub_extend := @vanish_sub_extend'
  sextend_eq := @sextend_eq'
  tendsto_sextend := @tendsto_sextend'
  sextend_intrinsic := @sextend_intrinsic'
  flip_pconv := @flip_pconv'
  spmul_const := @spmul_const'
  bd_pconv := @bd_pconv'
  bd_tail_pconv := @bd_tail_pconv'
  bd_sub_pconv := @bd_sub_pconv'
  gone_pconv := @gone_pconv'
  gone_convOp := @gone_convOp'
  entry_pmul := @entry_pmul'
  flip_pmul := @flip_pmul'
  pmul_const := @pmul_const'
  bd_pmul := @bd_pmul'
  bd_tail_pmul := @bd_tail_pmul'
  bd_sub_pmul := @bd_sub_pmul'
  bd_change_pmul := @bd_change_pmul'
  tame_sub_pmul := @tame_sub_pmul'
  vanish_pmul := @vanish_pmul'
  vanish_vmulOp := @vanish_vmulOp'

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.makeParaAPI

end

/-!
## Physical paraproduct estimates and realization

Scalarizing real fibers along a basis. The key bookkeeping device
`Realize` is a Fourier-side specification like `Physical.Sends`,
but for bilinear operations. With it we may use high regularity for
identification purposes while proving estimates at low regularity.

Also: the physical partial-sum formula used for nonlinear paralinearization.
-/

open Set Filter Topology ParaCfg ParaLocal
open scoped FastInstances FastInstances.Normed

variable {n : ℕ} {E F : Type} {r s t A B : ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : V n → E →L[ℝ] F} {f : V n → E} {g g' : V n → F}

namespace Bilinear

def row (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  ((Module.finBasis ℝ E).coord i).toContinuousLinearMap

def col (L : F →L[ℝ] ℝ) (i : Fin (Module.finrank ℝ E)) :
    (E →L[ℝ] F) →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.apply ℝ F (Module.finBasis ℝ E i))

def cfield (L : F →L[ℝ] ℝ) (g : V n → F) (x : V n) : ℂ := ↑(L (g x))

lemma cfield_cont (L : F →L[ℝ] ℝ) (hg : Continuous g) : Continuous (cfield L g) :=
  Complex.continuous_ofReal.comp (L.continuous.comp hg)

lemma col_bound (L : F →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (i) :
    ‖col L i‖ ≤ ‖Module.finBasis ℝ E i‖ :=
  (L.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) <| fun w =>
      (w.le_opNorm _).trans_eq (mul_comm ..)))

abbrev Rule (n : ℕ) := Arr (Λ n) → Op (Λ n) (Λ n)

/-- Fourier specification for a bilinear operation in physical space. -/
structure Realize (P : Rule n) (a : V n → E →L[ℝ] F) (f : V n → E) (g : V n → F) : Prop where
  per : TPer g
  continuous : Continuous g
  ray (L : F →L[ℝ] ℝ) :
    rayAnalyze L g = ∑ i, P (rayAnalyze (col L i) a) (rayAnalyze (row i) f)

variable {P P' : Rule n}

lemma Realize.unique (h : Realize P a f g) (h' : Realize P a f g') : g = g' :=
  eq_of_ray h.per h.continuous h'.per h'.continuous fun L => (h.ray L).trans (h'.ray L).symm

lemma Realize.sub (h : Realize P a f g) (h' : Realize P' a f g') :
    Realize (P-P') a f (g-g') :=
  ⟨h.per.sub h'.per, h.continuous.sub h'.continuous, fun L => by
    rw [map_sub, h.ray, h'.ray, ← Finset.sum_sub_distrib]
    rfl⟩

variable {D S T : Op (Λ n) (Λ n)}

lemma Realize.pre {a' f'} (h : Realize P a' f' g)
    (ha : Physical.Sends D a a') (hf : Physical.Sends S f f') :
    Realize (fun A => P (D A) ∘ₗ S) a f g :=
  ⟨h.per, h.continuous, fun L => by simp only [h.ray, ha.ray, hf.ray, LinearMap.comp_apply]⟩

lemma Realize.post (h : Realize P a f g) (hg : Physical.Sends T g g') :
    Realize (fun A => T ∘ₗ P A) a f g' :=
  ⟨hg.per, hg.continuous, fun L => by simp only [hg.ray, h.ray, map_sum, LinearMap.comp_apply]⟩

lemma Realize.sum {ι : Type*} {z : Finset ι} {P : ι → Rule n} {g : ι → V n → F}
    (h : ∀ i ∈ z, Realize (P i) a f (g i)) :
    Realize (∑ i ∈ z, P i) a f (∑ i ∈ z, g i) := by
  refine ⟨fun x k => ?_, ?_, fun L => ?_⟩
  · simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (h i hi).per x k
  · rw [show (∑ i ∈ z, g i) = fun x => ∑ i ∈ z, g i x by ext; simp]
    exact continuous_finsetSum z (fun i hi => (h i hi).continuous)
  simp only [map_sum, Finset.sum_apply, LinearMap.sum_apply]
  rw [Finset.sum_comm (s := Finset.univ)]
  exact Finset.sum_congr rfl fun i hi => (h i hi).ray L

lemma col_repr (L : F →L[ℝ] ℝ) (a : E →L[ℝ] F) (v : E) :
    (L (a v) : ℂ) = ∑ i, (col L i a : ℂ) * row i v := by
  conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr v, map_sum, map_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, map_smul, smul_eq_mul, Complex.ofReal_mul, mul_comm]
    rfl

lemma realize_product (pa : TPer a) (ca : Continuous a) (pf : TPer f) (cf : Continuous f) :
    Realize convOp a f (fun x => a x (f x)) := by
  refine ⟨fun x k => ?_, ca.clm_apply cf, fun L => ?_⟩
  · simp only [pa x k, pf x k]
  have he : (fun x => (L (a x (f x)) : ℂ)) = ∑ i, cfield (col L i) a * cfield (row i) f :=
    funext fun x => by rw [Finset.sum_apply]; exact col_repr ..
  rw [rayAnalyze_def, he, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (mulOp_analyze (memLp_tvol (cfield_cont (col L i) ca) _)
    (memLp_tvol (cfield_cont (row i) cf) _)).symm

lemma Realize.bound (h : Realize P a f g)
    {u v w : Wt (Λ n)} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ {x X}, Ball u x X → Bd v w (P x) (C * X))
    (ha : TorBall u a A) (hf : TorBall v f B) :
    TorBall w g ((1 + frameCost E) * C * A * B) := by
  refine TorBall.of_test h.per h.continuous fun L hL => ?_
  rw [h.ray L]
  have hcol (i) := (ha.ray (col L i)).mono (mul_le_mul_of_nonneg_right (col_bound L hL i) ha.nonneg)
  refine (Ball.sum (fun i _ => (hb (hcol i)).ap (hf.ray (row i)))).mono ?_
  rw [add_mul, add_mul, add_mul, one_mul]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hC ha.nonneg) hf.nonneg))
  simp only [row, frameCost, Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)

variable [FiniteDimensional ℝ F]

lemma realize_of_synth
    (h : ∀ L, cfield L g = synth (∑ i, P (rayAnalyze (col L i) a) (rayAnalyze (row i) f)))
    (hs : ∀ L, Summable (∑ i, P (rayAnalyze (col L i) a) (rayAnalyze (row i) f))) :
    Realize P a f g := by
  refine ⟨fun x k => real_dual_ext fun L => Complex.ofReal_injective ?_, ?_, fun L => ?_⟩
  · change cfield L g _ = cfield L g _
    rw [h]
    exact tper_synth _ _ _
  · refine continuous_iff_continuousAt.mpr fun x => tendsto_of_ray fun L => ?_
    have : Continuous (cfield L g) := by rw [h]; exact continuous_synth (hs L)
    exact (Complex.continuous_re.comp this).tendsto x
  · change analyze (cfield L g) = _
    rw [h, analyze_synth (hs L)]

lemma phys_cfield [ParaAPI] (c : ParaCfg n) (a : V n → E →L[ℝ] F) (f : V n → E)
    (L : F →L[ℝ] ℝ) :
    cfield L (c.phys a f) =
      synth (∑ i, c.pconv (rayAnalyze (col L i) a) (rayAnalyze (row i) f)) :=
  c.phys_project_sum a (Complex.ofRealCLM.comp L)
    (fun i => Complex.ofRealCLM.comp (row i))
    (fun i => cfield (col L i) a) (fun _ _ => col_repr ..) f

end Bilinear

open Bilinear

variable [FiniteDimensional ℝ F] [ParaAPI]

lemma ParaCfg.realize_phys (c : ParaCfg n)
    (ha : TorBall (sob r) a A) (hf : TorBall (sob s) f B)
    (hr : n+3 ≤ r) (hs : (n:ℝ)/2 < s) :
    Realize c.pconv a f (c.phys a f) := by
  obtain ⟨_, _, hb⟩ := c.stencil.bd_pconv hr s
  refine realize_of_synth (phys_cfield c a f) (fun L => ?_)
  exact (Ball.sum (fun i _ => (hb c rfl (ha.ray (col L i))).ap (hf.ray (row i)))).fits.summable_sob hs

omit [ParaAPI] in
private lemma enough {s : ℝ} (hs : n + 2 ≤ s) : (n:ℝ)/2 < s := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma ParaCfg.realize_phys_of (c : ParaCfg n) (hr : n+3 ≤ r)
    (ha : TorBall (sob r) a A) (hf : (torGauge (sob (n+2))).mem f) :
    Realize c.pconv a f (c.phys a f) :=
  let ⟨_, hf⟩ := hf
  c.realize_phys ha hf hr (enough le_rfl)

namespace Stencil

variable (st : Stencil n)

lemma bd_phys_low (hr : n+3 ≤ r) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st →
      ∀ {a : V n → E →L[ℝ] F} {A f B},
      TorBall (sob r) a A → TorBall (sob s) f B → (torGauge (sob (n+2))).mem f →
      TorBall (sob s) (c.phys a f) (C * c.scale ^ |s| * A * B) := by
  obtain ⟨C, hC, hb⟩ := st.bd_pconv hr s
  have := frameCost_nonneg E
  refine ⟨(1+frameCost E)*C, by positivity, fun c he a A f B ha hf hm => ?_⟩
  rw [mul_assoc _ C]
  exact (c.realize_phys_of hr ha hm).bound
    (mul_nonneg hC.le (Real.rpow_nonneg c.scale_pos.le _)) (hb c he) ha hf

lemma bd_sub_phys_low {σ : ℝ} (hg : ParaGain n r s t σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st → c.coarse →
      ∀ {a : V n → E →L[ℝ] F} {A f B},
      TorBall (sob r) a A → TorBall (sob s) f B → (torGauge (sob (n+2))).mem f →
      TorBall (sob t) (fun x => a x (f x) - c.phys a f x) (C * c.scale ^ (-σ) * A * B) := by
  obtain ⟨C, hC, hb⟩ := st.bd_sub_pconv hg
  have := frameCost_nonneg E
  refine ⟨(1+frameCost E)*C, by positivity, fun c he hc a A f B ha hf hm => ?_⟩
  rw [mul_assoc _ C]
  exact ((realize_product ha.per ha.continuous hf.per hf.continuous).sub
    (c.realize_phys_of hg.reg ha hm)).bound (mul_nonneg hC.le (Real.rpow_nonneg c.scale_pos.le _))
      (hb c he hc) ha hf

lemma bd_change_phys_low (hr : n+3 ≤ r) (s t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ (c d : ParaCfg n), c.stencil = st → d.stencil = st →
      ∀ {a : V n → E →L[ℝ] F} {A f B},
      TorBall (sob r) a A → TorBall (sob s) f B → (torGauge (sob (n+2))).mem f →
      TorBall (sob t) (c.phys a f - d.phys a f) (C * (c.scale + d.scale)^p * A * B) := by
  obtain ⟨C, hC, hb⟩ := st.bd_bop (fun p => p.good_change hr s t)
  have := frameCost_nonneg E
  refine ⟨(1+frameCost E)*C, by positivity, Patch.changeLoss s t, fun c d he he' a A f B ha hf hm => ?_⟩
  rw [mul_assoc _ C]
  have := add_pos c.scale_pos d.scale_pos
  refine ((c.realize_phys_of hr ha hm).sub (d.realize_phys_of hr ha hm)).bound
    (by positivity) (fun hx => ?_) ha hf
  rw [Pi.sub_apply, pconv_bop, pconv_bop, he, he', ← bop_sub]
  exact hb (c, d) hx

/-- No base term requirement, paying polynomially. -/
lemma bd_sub_phys_poly (hg : ParaGain n r s t 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ (c : ParaCfg n), c.stencil = st →
      ∀ {a : V n → E →L[ℝ] F} {A f B},
      TorBall (sob r) a A → TorBall (sob s) f B → (torGauge (sob (n+2))).mem f →
      TorBall (sob t) ((fun x => a x (f x)) - c.phys a f) (C * c.scale^p * A * B) := by
  obtain ⟨C, hC, h⟩ := st.bd_sub_phys_low (E := E) (F := F) hg
  obtain ⟨D, hD, p, g⟩ := st.bd_change_phys_low (E := E) (F := F) hg.reg s t
  refine ⟨C + D * 2^p, by positivity, p, fun c he a A f B ha hf hm => ?_⟩
  let d := {c with coarse := true}
  have hb := (h d he rfl ha hf hm).add (g d c he he ha hf hm)
  simp only [show d.scale = c.scale from rfl, neg_zero, Real.rpow_zero, mul_one,
    ← two_mul, mul_pow] at hb
  rw [← sub_add_sub_cancel _ (d.phys a f)]
  refine hb.mono ?_
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ha.nonneg) hf.nonneg
  rw [add_mul, mul_assoc D]
  exact add_le_add (le_mul_of_one_le_right hC.le (one_le_pow₀ c.one_le_scale)) le_rfl

lemma bd_phys' (hr : n+3 ≤ r) (hs : n+2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ParaCfg n), c.stencil = st →
      ∀ {a : V n → E →L[ℝ] F} {A f B},
      TorBall (sob r) a A → TorBall (sob s) f B →
      TorBall (sob s) (c.phys a f) (C * c.scale ^ s * A * B) := by
  obtain ⟨C, hC, h⟩ := st.bd_phys_low (E := E) (F := F) hr s
  rw [abs_of_nonneg (le_trans (by positivity) hs)] at h
  exact ⟨C, hC, fun c he _ _ _ _ ha hf => h c he ha hf ⟨_, hf.wmono (sob_mono hs)⟩⟩

end Stencil

namespace ParaCfg

lemma phys_local' (c : ParaCfg n) {O U : Set (V n)}
    (h : c.stencil.Samples O U) (hU : TorOpen U)
    (hr : n+3 ≤ r) (hs : n+2 ≤ s)
    (ha : (torGauge (sob r)).mem a) (hf : (torGauge (sob s)).mem f)
    (hz : EqOn a 0 O ∨ EqOn f 0 O) : EqOn (c.phys a f) 0 U := by
  obtain ⟨_, ha : TorBall ..⟩ := ha
  obtain ⟨_, hf : TorBall ..⟩ := hf
  have H := c.realize_phys ha hf hr (enough hs)
  refine Stencil.Samples.zero_of_gone_ray hU H.per H.continuous fun L => ?_
  rw [H.ray]
  exact Gone.sum fun i _ => c.gone_pconv h hr (ha.ray _).fits (hf.ray _).fits.distr
    (hz.imp (fun z => Stencil.Samples.gone_ray z ha.continuous _)
      (fun z => Stencil.Samples.gone_ray z hf.continuous _))

lemma phys_const' (c : ParaCfg n) (hc : c.coarse) (p : E →L[ℝ] F)
    (hs : n+2 ≤ s) (hf : (torGauge (sob s)).mem f) :
    c.phys (fun _ => p) f = p ∘ f := by
  obtain ⟨_, hf : TorBall ..⟩ := hf
  funext x
  refine real_dual_ext fun L => Complex.ofReal_injective ?_
  have h := c.phys_project_sum (fun _ => p) (Complex.ofRealCLM.comp L)
    (fun _ : Unit => Complex.ofRealCLM.comp (L.comp p)) (fun _ _ => 1)
    (by intros; simp) f
  simp only [c.spmul_const hc, one_smul, LinearMap.id_apply, Fintype.sum_unique] at h
  exact congrFun (h.trans (hf.synth_ray (fits_one_sob (enough hs)) (L.comp p))) x

end ParaCfg

lemma ParaCfg.tendsto_phys' (c : ParaCfg n) {I : Type*} {l : Filter I}
    (hr : n + 3 < r) (hs : n + 2 < s)
    {a : I → V n → E →L[ℝ] F} {f : I → V n → E} {a₀ f₀}
    (ba : ∀ᶠ i in l, TorBall (sob r) (a i) A) (bf : ∀ᶠ i in l, TorBall (sob s) (f i) B)
    (ha : Tendsto a l (𝓝 a₀)) (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun i => c.phys (a i) (f i)) l (𝓝 (c.phys a₀ f₀)) := by
  obtain rfl|hl := l.eq_or_neBot
  · exact tendsto_bot
  obtain ⟨C, -, h⟩ := c.stencil.bd_phys' (E := E) (F := F) le_rfl le_rfl
  apply tendsto_pi_nhds.mpr
  apply TendstoUniformly.tendsto_at
  apply tor_uniform_of_gauge (fits_one_sob (enough le_rfl))
  intro ε hε
  let D := C * c.scale ^ ((n:ℝ)+2)
  have ht : Tendsto (fun δ => D * δ * B + D * A * δ) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((hi.const_mul D).mul_const B).add (hi.const_mul (D*A))
  obtain ⟨δ, hδ, hδε⟩ :=
    (Eventually.and (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin)
      (ht.eventually (ge_mem_nhds hε))).exists
  have hnr := enough (show (n:ℝ)+2 ≤ r by linarith only [hr])
  have ba₀ := (TorBall.of_tendsto (fits_one_sob hnr) ha ba).wmono (sob_mono hr.le)
  filter_upwards [bf, tor_tendsto_sob hnr hr ha ba δ hδ,
     tor_tendsto_sob (enough hs.le) hs hf bf δ hδ] with i hfi hai hfi'
  have hx := (h c rfl hai (hfi.wmono (sob_mono hs.le))).add (h c rfl ba₀ hfi')
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_add_sub_cancel] at hx
  exact hx.mono hδε

/-! ## Providers -/

theorem makeParaPhysAPI : ParaPhysAPI where
  bd_smoothPhys := fun st => fun _ hle => st.bd_smoothPhys' hle
  bd_sub_smoothPhys := fun st => fun _ hle => st.bd_sub_smoothPhys' hle
  support_smoothPhys := fun h k => fun _ hc hz => h.support_smoothPhys' k hc hz
  tendsto_smoothPhys := fun st => fun _ => fun hf => st.tendsto_smoothPhys' hf
  bd_extendPhys := fun st => fun hs => st.bd_extendPhys' (enough hs)
  extendPhys_zero := fun h => fun _ hc hz => h.extendPhys_zero' hc hz
  eqOn_extendPhys := fun h => fun hs => fun hf => h.eqOn_extendPhys' (enough hs) hf
  extendPhys_eq := fun h => fun hs => fun hf hz => h.extendPhys_eq' (enough hs) hf hz
  extendPhys_intrinsic := fun st => fun hk => st.extendPhys_intrinsic' hk
  extendPhys_indicator := fun h => fun _ hc => h.extendPhys_indicator' hc
  phys_natural := fun c => fun a a' p q h f =>
    Physical.contract_natural c.star_sphys a a' p.toLinearMap q.toLinearMap h f
  phys_intertwine := fun c => c.phys_vproject
  phys_const := fun c hc p => fun hs => fun hf => c.phys_const' hc p hs hf
  bd_phys := fun st => fun hr hs => st.bd_phys' hr hs
  phys_local := fun c => fun h hU => fun hr hs => fun ha => fun hf hz => c.phys_local' h hU hr hs ha hf hz
  bd_sub_phys := by
    intro n E F _ _ _ _ _ _ st r s t σ hg hs
    obtain ⟨C, hC, h⟩ := st.bd_sub_phys_low (E := E) (F := F) hg
    exact ⟨C, hC, fun c he hc a A f B ha hf => h c he hc ha hf ⟨_, hf.wmono (sob_mono hs)⟩⟩
  bd_change_phys := by
    intro n E F _ _ _ _ _ _ st r s hr hs t
    obtain ⟨C, hC, p, h⟩ := st.bd_change_phys_low (E := E) (F := F) hr s t
    exact ⟨C, hC, p, fun c d he he' a A f B ha hf => h c d he he' ha hf ⟨_, hf.wmono (sob_mono hs)⟩⟩

theorem makeParaExtraAPI : ParaExtraAPI where
  tendsto_extendPhys := fun st => fun hO hΩ hl => fun hs => fun hb hf =>
    st.tendsto_extendPhys' hO hΩ hl (enough hs) hb hf
  tendsto_phys := fun c => fun hr hs => fun ba bf ha hf => c.tendsto_phys' hr hs ba bf ha hf
  tor_canon_local := fun st => st.tor_canon_local' (enough le_rfl)
  tame_zero := fun st => st.tame_zero'
  tame_one := fun st => st.tame_one'

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.makeParaPhysAPI SmoothBranching.Micro.makeParaExtraAPI

/-! ## Patch estimates and physical partial sums -/

section
omit [ParaAPI]

namespace Patch

variable (p : Patch n)

def lowPhys (k : ℕ) : (V n → E) →ₗ[ℝ] V n → E := Physical.lift (p.low k)

def bandPhys (k : ℕ) : (V n → E) →ₗ[ℝ] V n → E := Physical.lift (p.band k)

lemma bandPhys_succ (k) :
    p.bandPhys (E := E) (k+1) = p.lowPhys (k+1) - p.lowPhys k := by
  simp only [bandPhys, lowPhys, band_succ, map_sub]

omit [FiniteDimensional ℝ E] in
private lemma distr_ray (hf : Continuous f) (L : E →L[ℝ] ℝ) :
    Distr (rayAnalyze L f) := by
  refine ⟨0, ?_⟩
  rw [sob_zero]
  exact fits_analyze (memLp_tvol (cfield_cont L hf) _)

lemma sends_low (hf : Continuous f) (k) :
    Physical.Sends (p.low k) f (p.lowPhys k f) :=
  Physical.sends_lift (p.flip_low k) fun L => (p.rapid_low _ (distr_ray hf L)).summable

lemma sends_band (hf : Continuous f) (k) :
    Physical.Sends (p.band k) f (p.bandPhys k f) :=
  Physical.sends_lift (p.flip_band k) fun L => (p.rapid_band _ (distr_ray hf L)).summable

lemma bd_lowPhys (h : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ k {f : V n → E} {A}, TorBall (sob s) f A →
      TorBall (sob t) (p.lowPhys k f) (C * dyad k ^ (t-s) * A) :=
  let ⟨_, hC, h⟩ := p.bd_low h
  ⟨_, hC, fun k _ _ hf => (p.sends_low hf.continuous k).torBall hf (h k)⟩

lemma bd_sub_lowPhys (h : t ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k {f : V n → E} {A}, TorBall (sob s) f A →
      TorBall (sob t) (f - p.lowPhys k f) (C * dyad k ^ (t-s) * A) :=
  let ⟨_, hC, h⟩ := p.bd_sub_low h
  ⟨_, hC, fun k _ _ hf => ((Physical.sends_id hf.per hf.continuous).sub
    (p.sends_low hf.continuous k)).torBall hf (h k)⟩

lemma bd_bandPhys (s t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k {f : V n → E} {A}, TorBall (sob s) f A →
      TorBall (sob t) (p.bandPhys k f) (C * dyad k ^ (t-s) * A) :=
  let ⟨_, hC, h⟩ := (p.annular_δ (s-t)).bd
  ⟨_, hC, fun k _ _ hf => (p.sends_band hf.continuous k).torBall hf (h k)⟩

lemma tendsto_lowPhys (hs : (n:ℝ)/2 < s) (hf : (torGauge (sob s)).mem f) :
    Tendsto (fun k => p.lowPhys k f) atTop (𝓝 f) := by
  obtain ⟨A, hf : TorBall ..⟩ := hf
  obtain ⟨t, ht, hts⟩ := exists_between hs
  obtain ⟨C, _, h⟩ := p.bd_sub_lowPhys (E := E) hts.le
  apply tendsto_pi_nhds.mpr
  apply TendstoUniformly.tendsto_at
  apply tor_uniform_of_gauge (fits_one_sob ht)
  intro ε hε
  have ht' : Tendsto (fun k => C * dyad k ^ (t-s) * A) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (sub_pos.mpr hts)).comp tendsto_dyad).const_mul C).mul_const A
  filter_upwards [ht'.eventually (ge_mem_nhds hε)] with k hk
  exact (show -(f - p.lowPhys k f) = _ by rw [neg_sub]) ▸ (h k hf).neg.mono hk

def weightPhys : (V n → E) →ₗ[ℝ] V n → E where
  toFun f x := p.χ x • f x
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

omit [FiniteDimensional ℝ E] in
lemma weightPhys_apply (f : V n → E) (x) : p.weightPhys f x = p.χ x • f x := rfl

omit [FiniteDimensional ℝ E] in
lemma sends_weight (pf : TPer f) (cf : Continuous f) :
    Physical.Sends p.weight f (p.weightPhys f) := by
  refine ⟨fun x k => ?_, p.smooth.continuous.smul cf, fun L => ?_⟩
  · rw [weightPhys_apply, weightPhys_apply, p.per x k, pf x k]
  rw [weight, rayAnalyze_def, rayAnalyze_def]
  change _ = mulOp p.χC (analyze (cfield L f))
  rw [mulOp_analyze (memLp_tvol p.χC_smooth.continuous _) (memLp_tvol (cfield_cont L cf) _)]
  apply congrArg analyze
  funext x
  rw [weightPhys_apply, map_smul, smul_eq_mul, Complex.ofReal_mul]
  rfl

omit [FiniteDimensional ℝ E] in
lemma bd_weightPhys (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : V n → E} {A}, TorBall (sob s) f A →
      TorBall (sob s) (p.weightPhys f) (C * A) :=
  let ⟨C, hC⟩ := p.weight_maps s
  ⟨C+1, add_pos_of_nonneg_of_pos hC.nonneg one_pos, fun hf =>
    (p.sends_weight hf.per hf.continuous).torBall hf
      (hC.mono (le_add_of_nonneg_right zero_le_one))⟩

def highSum (j N : ℕ) (a : V n → E →L[ℝ] F) (f : V n → E) :=
  ∑ k ∈ Finset.Ioc j N, (fun x => p.lowPhys (slow k) a x (p.bandPhys k f x))

def highRule (j N : ℕ) : Rule n :=
  ∑ k ∈ Finset.Ioc j N, (fun A => convOp (p.low (slow k) A) ∘ₗ p.band k)

lemma realize_high (ca : Continuous a) (cf : Continuous f) (j N) :
    Realize (p.highRule j N) a f (p.highSum j N a f) :=
  .sum fun k _ =>
    let l := p.sends_low ca (slow k)
    let b := p.sends_band cf k
    (realize_product l.per l.continuous b.per b.continuous).pre l b

end Patch

namespace Bilinear

omit [FiniteDimensional ℝ F] in
lemma Realize.recover {P : Rule n} (h : Realize P a f g) {L : F →L[ℝ] ℝ}
    (hs : (n:ℝ)/2 < s) (hb : Fits (sob s) (rayAnalyze L g)) (x) :
    (synth (rayAnalyze L g) x).re = L (g x) :=
  congrArg Complex.re (congrFun (synth_analyze (h.per.map (Complex.ofRealCLM.comp L))
    (cfield_cont L h.continuous) (hb.summable_sob hs)) x)

lemma Realize.tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {P : Rule n} {Pi : ι → Rule n} {gi : ι → V n → F}
    (h : Realize P a f g) (hi : ∀ i, Realize (Pi i) a f (gi i))
    (hs : (n:ℝ)/2 < s) (ha : TorBall (sob r) a A) (hf : TorBall (sob s) f B)
    (ht : ∀ {u v}, Fits (sob r) u → Fits (sob s) v →
      WeakAt s (fun i => Pi i u v) l (P u v)) :
    Tendsto gi l (𝓝 g) := by
  refine tendsto_pi_nhds.mpr fun x => tendsto_of_ray fun L => ?_
  have hw : WeakAt s (fun i => rayAnalyze L (gi i)) l (rayAnalyze L g) := by
    simp only [h.ray, (hi _).ray]
    exact .sum fun _ => ht (ha.ray _).fits (hf.ray _).fits
  obtain ⟨_, hb⟩ := hw.bounded
  rw [← h.recover hs hw.fits]
  exact ((Complex.continuous_re.tendsto _).comp
    ((synth_uniform (fits_one_sob hs) hw.tendsto hb).tendsto_at x)).congr'
      (hb.mono fun i hb => (hi i).recover hs hb.fits x)

end Bilinear

namespace Stencil

variable (st : Stencil n)

/-- Physical blending. -/
def blendPhys : (Patch n → V n → E) →ₗ[ℝ] V n → E :=
  ∑ i, (st.patch i).weightPhys ∘ₗ LinearMap.proj (st.patch i)

omit [FiniteDimensional ℝ E]

lemma blendPhys_eq (f : Patch n → V n → E) :
    st.blendPhys f = ∑ i, (st.patch i).weightPhys (f (st.patch i)) :=
  LinearMap.sum_apply ..

lemma blendPhys_const (f : V n → E) :
    st.blendPhys (fun _ => f) = f := by
  funext x
  simp only [blendPhys_eq, Finset.sum_apply, Patch.weightPhys_apply, ← Finset.sum_smul,
            st.total, one_smul]

lemma blendPhys_tendsto {ι : Type*} {l : Filter ι}
    {f : Patch n → V n → E} {g : ι → Patch n → V n → E}
    (h : ∀ i, Tendsto (fun j => g j (st.patch i)) l (𝓝 (f (st.patch i)))) :
    Tendsto (fun j => st.blendPhys (g j)) l (𝓝 (st.blendPhys f)) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  simp only [blendPhys_eq, Finset.sum_apply, Patch.weightPhys_apply]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.smul (tendsto_pi_nhds.mp (h i) x)

end Stencil

end

/-- Physical partial sum formula, with pointwise convergence. -/
lemma ParaCfg.tendsto_high (c : ParaCfg n) (hc : c.coarse = false)
    (hr : n+3 ≤ r) (hs : (n:ℝ)/2 < s) (ha : TorBall (sob r) a A) (hf : TorBall (sob s) f B) :
    Tendsto (fun N => c.stencil.blendPhys (fun p => p.highSum c.start N a f)) atTop
      (𝓝 (c.phys a f)) := by
  let piece (N) (p : Patch n) : Rule n := fun u => p.weight ∘ₗ p.highRule c.start N u
  refine (c.realize_phys ha hf hr hs).tendsto
    (Pi := fun N => ∑ i, piece N (c.stencil.patch i)) ?_ hs ha hf ?_
  · intro N
    rw [Stencil.blendPhys_eq]
    refine Realize.sum fun i _ => ?_
    have h := (c.stencil.patch i).realize_high ha.continuous hf.continuous c.start N
    exact h.post ((c.stencil.patch i).sends_weight h.per h.continuous)
  · intro u v hu hv
    simp only [Finset.sum_apply, LinearMap.sum_apply, pconv_eq, c.tail_sym hc,
               Stencil.glue_eq, piece, LinearMap.comp_apply]
    refine WeakAt.sum fun i => WeakAt.map ?_ ((c.stencil.patch i).weight_maps s)
    simp only [Patch.highRule, Finset.sum_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    exact (c.stencil.patch i).weak_tail hr hu hv c.start

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
