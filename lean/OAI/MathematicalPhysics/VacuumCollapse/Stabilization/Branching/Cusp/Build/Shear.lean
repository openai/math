module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Indicial
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Flash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build

open scoped Names

open_stabilization_methods

/-!
# The sheared coefficients

Weights of Taylor monomials in a comoving wave operator. See Hc4 and V.F2.
At each time, shear to coordinates that will roll with the anisotropic
dilation near the tip, but coincide with the original coordinates at this
time slice. The alignment pattern implies that the only terms that may have
gain below −1 plus 0.47 times the common angular weight are the mixed
principal part and one lower-order coefficient, both evaluated at the tip.

Also apply this to the correction terms' allowed support.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.KArith

section
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

open scoped SmoothBranching.Weyl.Fast

open Indicial
variable {a : ℕ} {r : Rates} {I K : Type}
  [Fintype I] [DecidableEq I] [NormedRing K] [NormedAlgebra ℝ K]

set_option linter.unusedSectionVars false

section
variable (r : Rates) (p t : ℝ) (y : V 3)
local notation "δ" i:max j:max => (ite ((i : Fin 4) = j) (1 : ℝ) 0)
local notation "J" => (j2 (r.unroll p) (tx t y))

/-! ### Explicit shear and dilation

First two derivatives in terms of the unroll shift, then the corresponding
coefficient formulas. The shear is the case with scale one. -/
def shift (r : Rates) (i : Fin 4) (y : V 3) : ℝ :=
  (-r.drift4 i) * tx 0 y i

private lemma dz : (Rates.dil4 (-r)) (t - p) = r.dil4 (p - t) := by
  funext i; rw [Rates.dil4, Rates.drift4_neg, Pi.neg_apply, mul_neg, ← neg_mul, neg_sub]; rfl

private lemma jac (i j) :
    J.1.2 j i = r.dil4 (p - t) i * (δ i j + δ 0 j * shift r i y) := by
  change pd _ (r.unroll p) _ _ = _
  rw [Rates.pd_unroll, Rates.unroll_apply, tx_zero, dz, shift]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Rates.drift4_zero]; karith
  · rw [tx_succ, tx_succ]; karith

private lemma hes (i j k) :
    J.2 k j i = (r.dil4 (p - t) i * (-r.drift4 i)) *
      (δ 0 j * (δ i k + δ 0 k * shift r i y) + δ i j * δ 0 k) := by
  change pd _ (pd _ (r.unroll p)) _ _ = _
  rw [Rates.pd_pd_unroll, tx_zero, dz]
  rw [show pd _ (r.unroll p) _ _ = _ from jac r p t y i k]
  karith

private lemma row {E : Type} [AddCommMonoid E] [Module ℝ E] (v : Fin 4 → E) (i) :
    (∑ j, J.1.2 j i • v j) = r.dil4 (p - t) i • (v i + shift r i y • v 0) := by
  simp_rw [jac, mul_smul, ← Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]
  simp [ite_smul]

lemma unroll_a (l : LC I K) (i j) :
    (l.push J).a i j = (r.dil4 (p - t) i * r.dil4 (p - t) j) *
      ((l.a i j + shift r i y * l.a 0 j) +
        shift r j y * (l.a i 0 + shift r i y * l.a 0 0)) := by
  rw [LC.a_push, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, Jet1.jac_apply]
  simp_rw [mul_comm _ (J.1.2 _ j)]
  simp_rw [← smul_eq_mul (J.1.2 _ _)]
  rw [row]
  simp_rw [Matrix.mul_apply, Jet1.jac_apply]
  simp_rw [← smul_eq_mul (J.1.2 _ _)]
  rw [row r p t y (fun k => l.a k j), row r p t y (fun k => l.a k 0)]
  simp only [smul_eq_mul]; karith

private lemma box (A : Mat 4 4) (i) :
    boxJet A J.2 i = (r.dil4 (p - t) i * (-r.drift4 i)) *
      ((A i 0 + shift r i y * A 0 0) + A 0 i) := by
  simp only [boxJet, Finset.sum_apply, Pi.smul_apply, hes, smul_eq_mul]
  simp_rw [mul_left_comm (A _ _) (r.dil4 _ _ * _), ← Finset.mul_sum]
  congr 1
  simp [mul_add, Finset.sum_add_distrib]
  exact mul_comm ..

lemma unroll_b (l : LC I K) (i) :
    (l.push J).b i = r.dil4 (p - t) i • ((l.b i + shift r i y • l.b 0) +
      ((-r.drift4 i) * ((l.a i 0 + shift r i y * l.a 0 0) + l.a 0 i)) • 1) := by
  rw [LC.b_push, row, box, mul_assoc, mul_smul, ← smul_add]

@[simp] lemma shift_zero (i) : shift r i 0 = 0 := by simp [shift]

lemma shear_a (l : LC I K) (i j) :
    (shear r y l).a i j =
      (l.a i j + shift r i y * l.a 0 j) +
        shift r j y * (l.a i 0 + shift r i y * l.a 0 0) := by
  rw [shear, unroll_a]
  simp [Rates.dil4]

lemma shear_b (l : LC I K) (i) :
    (shear r y l).b i = (l.b i + shift r i y • l.b 0) +
      ((-r.drift4 i) * ((l.a i 0 + shift r i y * l.a 0 0) + l.a 0 i)) • 1 := by
  rw [shear, unroll_b]
  simp [Rates.dil4]

end

/-! ### Tidy coefficients

`low` is what is left in the shear after taking out the constant leading
operator. We record low-order cancellations also along the pure angular
plane: it is convenient to use the projection onto this plane to test the
pure angular Taylor coefficients. -/
def low (r : Rates) (l : V 3 → LC I K) (y : V 3) : LC I K :=
  shear r y (l y) - (l 0).leading r

lemma cd_low {k : ℕ∞ω} {l : V 3 → LC I K} {x}
    (hc : ContDiffAt ℝ k l x) : ContDiffAt ℝ k (low r l) x :=
  (cdAt_app₃ shear cd_shear contDiffAt_const contDiffAt_id hc).sub contDiffAt_const

def πa (i j : Fin 4) : LC I K →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ..)

lemma low_apply (l : V 3 → LC I K) (x) (i j) :
    (low r l x).a i j =
      (((l x).a i j + shift r i x * (l x).a 0 j) +
        shift r j x * ((l x).a i 0 + shift r i x * (l x).a 0 0)) -
          ((l 0).leading r).a i j :=
  congrArg (· - _) (shear_a ..)

lemma leading_a (l : LC I K) (i j) :
    (l.leading r).a i j =
      (if 0 = i ∧ 1 = j then l.a 0 1 else 0) + (if 1 = i ∧ 0 = j then l.a 0 1 else 0) := by
  simp only [LC.leading, LC.w, LC.a, Matrix.add_apply, Matrix.single_apply]

section
open SmoothBranching.Extensions

private lemma low_pd {l : V 3 → LC I K}
    (hc : DifferentiableAt ℝ l 0) (i j k : Fin 3) :
    pd k (fun x => (low r l x).a i.succ j.succ) 0 =
      pd k (fun x => (l x).a i.succ j.succ) 0 +
        (-r.speed i) * (if i = k then 1 else 0) * (l 0).a 0 j.succ +
        (-r.speed j) * (if j = k then 1 else 0) * (l 0).a i.succ 0 := by
  have d (i j) : DifferentiableAt ℝ (fun x => (l x).a i j) 0 :=
    (πa i j).differentiableAt.comp _ hc
  have s (i : Fin 3) : DifferentiableAt ℝ (shift r i.succ) 0 :=
    ((differentiableAt_pi.mp differentiableAt_id) i).const_mul _
  have p (i : Fin 3) : pd k (shift r i.succ) 0 =
      (-r.speed i) * (if i = k then 1 else 0) := by
    unfold shift; simp_rw [Rates.drift4_succ, tx_succ, pd_const_mul, pd_proj]
  simp_rw [low_apply]
  rw [pd_sub_const, pd_fun_add ((d _ _).fun_add ((s _).fun_mul (d _ _)))
      ((s _).fun_mul ((d _ _).fun_add ((s _).fun_mul (d _ _)))),
    pd_fun_add (d ..) ((s _).fun_mul (d _ _)), pd_fun_mul (s _) (d _ _),
    pd_fun_mul (s _) ((d _ _).fun_add ((s _).fun_mul (d _ _))), p, p]
  simp

open SmoothBranching.Taylor

private lemma restricted {f : V 3 → ℝ} (hf : ContDiffAt ℝ a f 0)
    (h : Taylor.cut a (fun y => f (tx 0 y)) = 0)
    {s} (hs : Multiset.card s ≤ a) (h0 : 0 ∉ s) :
    coeff f s = 0 := by
  have d : ContDiffAt ℝ a (fun y => f (tx 0 y)) 0 :=
    (by simpa using hf : ContDiffAt ℝ a f (tx 0 0)).fun_comp _
      (contDiffAt_const.tx contDiffAt_id)
  have h' := cut_comp_outer d (u := sp) contDiffAt_id.sp rfl
  have e (x) : tx 0 (sp x) = tx 0 (1 : V 2) * x := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    rfl
  simp_rw [h, e, Pi.zero_apply] at h'
  have w : powMon s (tx 0 1) = 1 := by
    simp [powMon_eq_prod, Fin.prod_univ_succ, h0]
  simpa [coeff_cut, hs, coeff_diag _ (hf.of_le (Nat.cast_le.mpr hs)), w]
    using congrArg (fun g => coeff g s) h'

end

/-- Low-order cancellations, stated coefficient by coefficient. -/
structure Tidy (a : ℕ) (s : Multiset (Fin 3)) (l : LC I K) : Prop where
  symm : l.a.IsSymm
  time : s = 0 → l.a 0 1 = 0
  radial : s = {0} → l.a 1 1 = 0
  angular : 0 ∉ s → s.card ≤ a → l.a 1 1 = 0
  shear (i : Fin 2) : 0 ∉ s → s.card ≤ 1 → l.a i.succ.succ 1 = 0
  first : s = 0 → l.b 1 = 0

open SmoothBranching.Taylor in
lemma tidy {n} (ha : 100 ≤ a) (hn : a ≤ n)
    (l : V 3 → LC I K)
    (hp : Targets a r (fun x => (l x).a))
    (hy : ∀ᶠ x in 𝓝 0, (l x).a.IsSymm)
    (hc : ContDiffAt ℝ n l 0)
    {s} (hs : Multiset.card s ≤ n) :
    Tidy a s (coeff (low r l) s) := by
  have cd := cd_low (r := r) hc
  have hw := hy.self_of_nhds.apply 0 1
  have d := hc.differentiableAt (by exact_mod_cast (show n ≠ 0 by omega))
  have pr (i j) : (coeff (low r l) s).a i j = coeff (fun x => (low r l x).a i j) s :=
    (coeff_clm (πa i j) (cd.of_le (Nat.cast_le.mpr hs))).symm
  have p (i j k : Fin 3) :
      coeff (fun x => (low r l x).a i.succ j.succ) {k} =
        pd k (fun x => (l x).a i.succ j.succ) 0 +
          (-r.speed i) * (if i = k then 1 else 0) * (l 0).a 0 j.succ +
          (-r.speed j) * (if j = k then 1 else 0) * (l 0).a i.succ 0 := by
    rw [coeff, Multiset.toList_singleton]; exact low_pd d ..
  constructor
  · apply Matrix.ext
    intro i j
    rw [Matrix.transpose_apply, pr, pr]
    apply congrFun
    apply coeff_congr
    filter_upwards [hy] with x hx
    rw [low_apply, low_apply, leading_a, leading_a, hx.apply i j, hx.apply i 0, hx.apply j 0]
    simp only [and_comm]
    karith
  · rintro rfl; simp [low_apply, leading_a]
  · rintro rfl
    rw [pr, show (1 : Fin 4) = Fin.succ 0 by rfl, p]
    rw [show (Fin.succ (0 : Fin 3)) = 1 by rfl, hp.radial, hw, Rates.speed_zero, ite_eq_left rfl]
    karith
  · intro h0 hk
    rw [pr]
    refine restricted ((πa 1 1).contDiff.contDiffAt.comp _
      (cd.of_le (Nat.cast_le.mpr hn))) ?_ hk h0
    change Taylor.cut a (fun y => (low r l (tx 0 y)).a 1 1) = 0
    have z (y) : shift r 1 (tx 0 y) = 0 := mul_zero _
    simp only [low_apply, z, zero_mul, add_zero, leading_a]
    simpa using hp.pure
  · intro i h0 hk
    rw [pr]
    rcases Nat.eq_zero_or_pos s.card with h|h
    · rw [Multiset.card_eq_zero.mp h, coeff_empty]
      simp [low_apply, leading_a, hp.mixed, (Fin.succ_ne_zero _).symm]
    · obtain ⟨j, rfl⟩ := Multiset.card_eq_one.mp (hk.antisymm h)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (show j ≠ 0 by simpa [eq_comm] using h0)
      rw [show (1 : Fin 4) = Fin.succ 0 by rfl, p, show (Fin.succ (0 : Fin 3)) = 1 by rfl, hp.diag]
      simp [(Fin.succ_ne_zero _).symm]
      split <;> karith
  · rintro rfl
    rw [coeff_empty]
    change (shear r 0 (l 0)).b 1 - (Pi.single 1 ((l 0).b 1 - (2 * r.κ * (l 0).w) • 1) : Fin 4 → Matrix I I K) 1 = 0
    rw [Pi.single_eq_same, shear_b, shift_zero, zero_smul, add_zero, zero_mul, add_zero,
        hw, sub_eq_zero, sub_eq_add_neg, ← neg_smul]
    congr 2
    change -r.κ * ((l 0).w + (l 0).w) = _
    karith

/-! ### Weights -/

def wt (r : Rates) (s : Multiset (Fin 3)) : ℝ :=
  (s.map r.weight).sum

@[simp] lemma wt_cons (i s) : wt r (i ::ₘ s) = r.weight i + wt r s := by simp [wt]
@[simp] lemma wt_zero : wt r 0 = 0 := by simp [wt]

lemma wt_sum (s) : wt r s = ∑ i, (s.count i : ℝ) * r.weight i := by
  induction s using Multiset.induction with
  | empty => simp
  | @cons i s ih =>
      rw [wt_cons, ih]
      simp [Multiset.count_cons, add_mul, Finset.sum_add_distrib]
      exact add_comm ..

lemma wt_min (hr : r.Valid a) (s) : r.α 0 * s.card ≤ wt r s := by
  induction s using Multiset.induction with
  | empty => simp
  | @cons i s ih =>
      rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, wt_cons, add_comm]
      exact add_le_add (hr.weight_min i) ih

lemma wt_max (hr : r.Valid a) (s) : wt r s ≤ s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | @cons i s ih =>
      rw [wt_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]
      exact add_le_add ih (hr.weight_le_one i)

lemma wt_lower (hr : r.Valid a) {m : ℕ} {s : Multiset (Fin 3)} (h : m ≤ s.card) :
    (0.999 * common a) * m ≤ wt r s :=
  (mul_le_mul (hr.α_lower' _).le (Nat.cast_le.mpr h) (by positivity) (hr.α_pos _).le).trans
    (wt_min hr _)

lemma wt_nn (hr : r.Valid a) (s) : 0 ≤ wt r s := by simpa using wt_lower hr (Nat.zero_le s.card)

/-- Weight per slot. Time is unweighted. -/
def w4 (r : Rates) : V 4 := tx 0 r.weight

def tag (r : Rates) : Pin → ℝ
  | .second i j => w4 r i + w4 r j
  | .first i => w4 r i
  | .constant => 0

lemma w4_bounds (hr : r.Valid a) (i) : w4 r i ∈ Icc 0 1 := by
  refine Fin.cases ⟨le_rfl, zero_le_one⟩ (fun i => ?_) i
  exact ⟨(hr.weight_pos i).le, hr.weight_le_one i⟩

lemma w4_slow (hr : r.Valid a) {i} (h : i ≠ 1) : w4 r i ≤ 1.001 * common a := by
  revert h
  refine Fin.cases ?_ (fun i => ?_) i
  · exact fun _ => mul_nonneg (by norm_num) (common_pos a).le
  · refine Fin.cases (fun h => (h rfl).elim) (fun i _ => ?_) i
    exact (hr.α_upper' i).le

lemma tag_bounds (hr : r.Valid a) (k) : tag r k ∈ Icc 0 2 := by
  cases k with
  | second i j =>
      exact ⟨add_nonneg (w4_bounds hr i).1 (w4_bounds hr j).1,
        (add_le_add (w4_bounds hr i).2 (w4_bounds hr j).2).trans (by norm_num)⟩
  | first i => exact ⟨(w4_bounds hr i).1, (w4_bounds hr i).2.trans (by norm_num)⟩
  | constant => exact ⟨le_rfl, by simp [tag]⟩

lemma gain_spatial (i) : (Pin.spatial i).gain r.weight = -w4 r i := by
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Pin.spatial, w4]

lemma gain_space (k : Pin) : k.space.gain r.weight = -tag r k := by
  cases k <;> simp [Pin.space, gain_spatial, tag, add_comm]

lemma gain_pin (k : Pin) (s) : (k.mono s).gain r.weight = wt r s - tag r k := by
  rw [Pin.mono, Mono.gain_add, gain_space, wt_sum]
  simp [Mono.gain, sub_eq_add_neg]

lemma gain_pin_basic (hr : r.Valid a) (k : Pin) (s) :
    -2 + (0.999 * common a) * s.card ≤ (k.mono s).gain r.weight := by
  rw [gain_pin, add_comm, ← sub_eq_add_neg]
  exact sub_le_sub (wt_lower hr le_rfl) (tag_bounds hr k).2

def onPin (l : LC I K) : Pin → Prop
  | .second i j => l.a i j ≠ 0
  | .first i => l.b i ≠ 0
  | .constant => l.c ≠ 0

section
variable {l : LC I K} {s : Multiset (Fin 3)}

private lemma wt_one (hr : r.Valid a) (h : 1 ≤ s.card) :
    0.999 * common a ≤ wt r s := by simpa using wt_lower hr h

private lemma radial (hr : r.Valid a) (h : Tidy a s l)
    (nz : l.a 1 1 ≠ 0) :
    1 + 0.47 * common a ≤ wt r s := by
  by_cases h0 : 0 ∈ s
  · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem h0
    rw [wt_cons, Rates.weight_zero]
    have hu : 0 < u.card :=
      Multiset.card_pos.mpr (by rintro rfl; exact nz (h.radial (by simp)))
    karith [wt_one hr hu, common_pos a]
  · have hk : a < s.card := not_le.mp fun hk => nz (h.angular h0 hk)
    apply le_trans _ (wt_min hr s)
    apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (hr.α_pos 0).le)
    rw [Nat.cast_succ]
    karith [hr.α_mul_a_add_one 0, common_pos a]

private lemma mixed (hr : r.Valid a) (h : Tidy a s l) (i)
    (nz : l.a i 1 ≠ 0) :
    w4 r i + 0.47 * common a ≤ wt r s := by
  revert nz
  refine Fin.cases (fun nz => ?_) (fun i => ?_) i
  · have hs := Multiset.card_pos.mpr (fun e => nz (h.time e))
    change 0 + _ ≤ _
    karith [wt_one hr hs, common_pos a]
  refine Fin.cases (radial hr h) (fun i nz => ?_) i
  change r.α i + _ ≤ _
  by_cases h0 : 0 ∈ s
  · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem h0
    rw [wt_cons, Rates.weight_zero]
    karith [hr.α_small i, common_small hr.large, wt_nn hr u]
  · have hs : 1 < s.card := not_le.mp fun e => nz (h.shear i h0 e)
    have d := wt_lower hr (m := 2) hs
    rw [Nat.cast_ofNat] at d
    karith [hr.α_upper' i, d, common_pos a]

lemma Tidy.gain (hr : r.Valid a) (h : Tidy a s l) {k : Pin} (nz : onPin l k) :
    0.47 * common a ≤ 1 + (k.mono s).gain r.weight := by
  rw [gain_pin]
  cases k with
  | second i j =>
      change l.a i j ≠ 0 at nz
      rw [tag]
      have e : w4 r 1 = 1 := rfl
      by_cases hi : i = 1
      · subst i
        rw [h.symm.apply j 1] at nz
        karith [e, mixed hr h _ nz]
      by_cases hj : j = 1
      · subst j
        karith [e, mixed hr h _ nz]
      karith [w4_slow hr hi, w4_slow hr hj, wt_nn hr s, common_small hr.large]
  | first i =>
      rw [tag]
      by_cases hi : i = 1
      · subst i
        change l.b 1 ≠ 0 at nz
        have hs := Multiset.card_pos.mpr (fun e => nz (h.first e))
        karith [show w4 r 1 = 1 from rfl, wt_one hr hs, common_pos a]
      karith [w4_slow hr hi, wt_nn hr s, common_small hr.large]
  | constant =>
      rw [tag]
      karith [wt_nn hr s, common_small hr.large]

end

/-! ## Leading term -/

lemma sum_pin {E : Type} [AddCommMonoid E] (f : Pin → E) :
    (∑ k, f k) =
      ((∑ i, ∑ j, f (.second i j)) + ∑ i, f (.first i)) + f .constant := by
  let e : (((Fin 4 × Fin 4) ⊕ Fin 4) ⊕ Unit) ≃ Pin := {
    toFun
      | .inl (.inl (i, j)) => .second i j
      | .inl (.inr i) => .first i
      | .inr _ => .constant
    invFun
      | .second i j => .inl (.inl (i, j))
      | .first i => .inl (.inr i)
      | .constant => .inr ()
    left_inv := by rintro ((⟨_, _⟩|_)|_) <;> rfl
    right_inv := by rintro (_|_|_) <;> rfl }
  rw [← e.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_unique (fun x : Unit => f (e (.inr x)))]; rfl

variable {n : ℕ} {θ : Turf}

lemma jar_as (l : Slice) (s : Taylor.through (Fin 3) n) :
    jar n l 0 s = Taylor.coeff l s := rfl

private lemma raw_const (l : LC SymIx ℝ) :
    raw (jar n (fun _ => l) 0) = Indicial.piece 0 l := by
  rw [raw, Fintype.sum_eq_single (⟨0, by simp⟩ : Taylor.through (Fin 3) n)]
  · rw [jar_as]; exact congrArg (Indicial.piece 0) Taylor.coeff_empty
  · intro s hs
    rw [jar_as, Taylor.coeff_const, ite_eq_right (fun e => hs (Subtype.ext e)), (lin_piece _).map_zero]

private lemma term_zero (k : Pin) (l) :
    k.term 0 l = WOp.singleₗ k.space (k.coeff l) := by
  rw [Pin.term, Pin.mono, show (0 : Multiset (Fin 3)).count = (0 : Fin 3 → ℕ) by ext; simp]
  simp [show Mono.poly 0 = 0 from rfl]

private lemma lead_piece (w : ℝ) (B : Mat 10 10) :
    Indicial.piece 0
      (Matrix.single 0 1 w + Matrix.single 1 0 w, Pi.single 1 B, 0) =
    (Pi.single 1 (WOp.single (Mono.D 0) ((2 * w) • 1)) : Triple) +
      (Pi.single 0 (WOp.single (Mono.D 0) B) : Triple) := by
  rw [Indicial.piece, sum_pin]
  simp only [term_zero, Pin.coeff, LC.a, LC.b, LC.c, Matrix.add_apply, Matrix.single_apply,
    add_smul, map_add, Pi.single_add, Finset.sum_add_distrib]
  simp [Pi.single_apply, ite_smul, apply_ite, ite_and]
  simp only [Pin.time, Pin.space, show Pin.spatial 0 = 0 from rfl,
    show Pin.spatial 1 = Mono.D 0 from rfl, zero_add, add_zero]
  rw [two_mul]
  have e := (WOp.singleₗ (Mono.D 0)).map_smul (w + w) (1 : Mat 10 10)
  change WOp.single _ _ = _ • WOp.single _ _ at e
  rw [e, add_smul, Pi.single_add]; rfl

lemma undo_D (B : Mat 10 10) :
    undo * WOp.single (Mono.D 0) B = WOp.C B := by
  rw [undo, WOp.letter, WOp.single_mul_deriv_right _ (by rfl),
    ← Mono.long_one, ← Mono.long_add, neg_add_cancel, one_mul, Mono.long_zero]
  rfl

lemma stamp_leading (l : LC SymIx ℝ) (hw : l.w ≠ 0) :
    stamp r (-2 * l.w)⁻¹ (jar n (fun _ => l.leading r) 0) = base (l.R r) := by
  funext j
  rw [stamp, raw_const, LC.leading, lead_piece, neg_mul, inv_neg, neg_neg]
  have e : (2 * l.w) ≠ 0 := mul_ne_zero (by norm_num) hw
  have b : (2 * l.w)⁻¹ • (l.b 1 - (2 * r.κ * l.w) • 1) = -l.redR r := by
    rw [smul_sub, smul_smul, show (2 * l.w)⁻¹ * (2 * r.κ * l.w) = r.κ by
          rw [show 2 * r.κ * l.w = (2 * l.w) * r.κ by karith, ← mul_assoc, inv_mul_cancel₀ e, one_mul],
       LC.redR, neg_sub]
  have pj : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases pj j with rfl|rfl|rfl <;> simp [base, slide, mul_add, -map_sub, -mul_inv_rev, undo_D]
  · rw [smul_comm _ r.drift, inv_smul_smul₀ e, ← WOp.C.map_smul, b, LC.R]
    simp [sub_eq_add_neg, add_comm]
  · rw [inv_smul_smul₀ e]

lemma over_low {l : Slice} (hc : ContDiffAt ℝ n l 0) (hw : (l 0).w ≠ 0) :
    overtone r n l = stamp r (-2 * (l 0).w)⁻¹ (jar n (low r l) 0) := by
  have cd : ContDiffAt ℝ n (fun y => shear r y (l y)) 0 :=
    cdAt_app₃ shear cd_shear contDiffAt_const contDiffAt_id hc
  rw [overtone, Indicial.write, ← stamp_leading (n := n) _ hw,
    ← (lin_stamp _ _).map_sub, Indicial.trace]
  unfold low
  apply congrArg
  funext s
  rw [Pi.sub_apply, jar_as, jar_as, jar_as, Taylor.coeff_sub
    (cd.of_le (Nat.cast_le.mpr (Taylor.mem_through.mp s.property))) contDiffAt_const]

/-! ## Support -/

lemma stamp_on (s e) (u : Copy n) {P : Mono → Prop}
    (h : ∀ (a : Taylor.through (Fin 3) n) (k : Pin), k.coeff (u a) ≠ 0 →
      ∀ m, (Mono.long (-1)).Compose (k.mono a) m → P m) (j) :
    (stamp s e u j).On P := by
  have hr : ∀ j, (raw u j).On (fun x => ∀ m, (Mono.long (-1)).Compose x m → P m) :=
    raw_on u h
  have hu : undo.On (fun m => m = Mono.long (-1)) := WOp.on_single rfl
  exact (hu.mul (slide_on hr _ _) (by rintro _ _ _ rfl hx hm; exact hx _ hm)).smul _

lemma gain_basic (hr : r.Valid a) {s} {k : Pin} {m}
    (h : (Mono.long (-1)).Compose (k.mono s) m) :
    -1 + (0.999 * common a) * s.card ≤ m.gain r.weight := by
  rw [h.gain_eq]
  have h1 : (Mono.long (-1)).gain r.weight = 1 := by simp
  karith [h1, gain_pin_basic hr k s]

lemma stamp_bound (hr : r.Valid a) (u : Copy n) (s e j) :
    (stamp s e u j).On (fun m => -1 ≤ m.gain r.weight) :=
  stamp_on _ _ _ (fun _ _ _ _ h => by
    have := common_pos a
    exact le_trans (le_add_of_nonneg_right (by positivity)) (gain_basic hr h)) _

-- Reserve also proportional to depth: using the very coarse lower
-- bound linear in depth offers an extra small multiple of the depth.

private lemma tidy_used {l : LC SymIx ℝ} {s} (ht : Tidy θ.a s l)
    (hs : s.card ≤ N θ) {k : Pin} (hnz : k.coeff l ≠ 0)
    {m} (h : (Mono.long (-1)).Compose (k.mono s) m) :
    Used θ 1 m := by
  have hz : onPin l k := by
    cases k with
    | second i j => exact fun h => hnz (by rw [Pin.coeff, h, zero_smul])
    | _ => exact hnz
  have hd : m.depth ≤ s.card + 3 := by
    apply le_trans h.depth_le
    rw [Mono.depth_long]
    have := k.depth_mono s
    omega
  have hg (r) (hr : Rates.Valid r θ.a) : 0.47 * common θ.a ≤ m.gain r.weight := by
    rw [h.gain_eq, show (Mono.long (-1)).gain r.weight = 1 by simp]
    exact ht.gain hr hz
  rw [Used, Allowed, Nat.cast_one, show θ.α = common θ.a from rfl]
  simp only [one_mul, mul_one]
  refine ⟨⟨by omega, ?_⟩, hg⟩
  intro r hr
  have p := common_pos θ.a
  refine ⟨le_trans (by gcongr; norm_num) (hg r hr), ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)) ?_
  rw [Nat.cast_add, Nat.cast_ofNat]
  have c : 0 ≤ 1 - 0.02 * common θ.a := by karith [common_small hr.large]
  karith [mul_le_mul_of_nonneg_left (hg r hr) c,
    mul_le_mul_of_nonneg_left (gain_basic hr h) (show 0 ≤ 0.02 * common θ.a by positivity),
    sq_common_small hr.large, p, show 0 ≤ common θ.a ^ 2 * (s.card : ℝ) by positivity]

lemma overtone_used (hr : r.Valid θ.a)
    (hna : θ.a ≤ n) (hn : n ≤ N θ) {l : V 4 → LC SymIx ℝ} {t}
    (hc : ContDiffAt ℝ n (fun y => l (tx t y)) 0)
    (hp : Pattern θ.a r l t) (hw : (l (tx t 0)).w ≠ 0) (j) :
    (overtone r n (fun y => l (tx t y)) j).On (Used θ 1) := by
  rw [over_low hc hw]
  apply stamp_on
  intro s k nz m h
  have hs := Taylor.mem_through.mp s.property
  rw [jar_as] at nz
  exact tidy_used (tidy hr.large hna _ hp.toTargets hp.symm hc hs) (hs.trans hn) nz h

/-! ## Trimming the order -/

/-- Pad the jet data with zeros: does not affect the triple. -/
def pad {m} (n : ℕ) (u : Copy m) : Copy n := fun s =>
  if h : s.val ∈ Taylor.through (Fin 3) m then u ⟨s.val, h⟩ else 0

lemma raw_pad {m} (h : m ≤ n) (u : Copy m) : raw (pad n u) = raw u := by
  symm
  apply Fintype.sum_of_injective
    (Set.inclusion (α := Multiset (Fin 3)) (Finset.coe_subset.mpr (Taylor.through_mono h)))
    (Set.inclusion_injective _)
  · intro s hs
    have e : s.val ∉ Taylor.through (Fin 3) m := fun e => hs ⟨⟨_, e⟩, rfl⟩
    rw [pad, dite_eq_right e, (lin_piece _).map_zero]
  · intro s
    rw [pad, dite_eq_left (by exact s.property)]
    rfl

lemma trim_write (hr : r.Valid θ.a) (hn : Deep θ n) (s l d0 j) :
    (Indicial.write s (N θ) d0 l j - Indicial.write s n d0 l j).On
      (fun m => 2 * reserve θ n ≤ m.gain r.weight) := by
  let u := Indicial.trace s n l
  have h : stamp s d0⁻¹ (pad (N θ) u) = stamp s d0⁻¹ u := by
    unfold stamp; rw [raw_pad hn.le]
  rw [Indicial.write, Indicial.write, ← h, ← Pi.sub_apply, ← (lin_stamp _ _).map_sub]
  apply stamp_on
  intro q k nz m hm
  have hc : n < q.val.card := by
    by_contra! e
    rw [Pi.sub_apply, pad, dite_eq_left (Taylor.mem_through.mpr e)] at nz
    apply nz
    unfold u Indicial.trace
    rw [jar_as, jar_as]
    simp only [sub_self, (k.lin_coeff).map_zero]
  have hp := common_pos θ.a
  have hr' : 10 * reserve θ n ≤ 0.999 * common θ.a * q.val.card := by
    rw [reserve, ← mul_assoc, show θ.α = common θ.a from rfl]
    exact mul_le_mul (by karith [sq_common_small hr.large, hp])
      (Nat.cast_le.mpr hc.le) (by positivity) (by positivity)
  karith [hr', hn.large, gain_basic hr hm]

lemma gain_opMode (hr : r.Valid a) (j : Mode a) :
    -1 ≤ (opMode j).gain r.weight := by
  cases j with
  | ang s =>
      rw [opMode, Mono.gain_add, Mono.gain_D, Rates.weight_zero]
      refine le_add_of_nonneg_left ?_
      unfold Mono.gain
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (by simp) (hr.weight_pos i).le)
  | move i =>
      rw [opMode, Mono.gain_D]
      exact neg_le_neg (hr.weight_le_one _)
  | mat i j =>
      rw [opMode, Mono.gain_add, Mono.gain_D, Mono.gain_X]
      exact (neg_le_neg (hr.weight_le_one i.succ)).trans (le_add_of_nonneg_left (hr.weight_pos _).le)
  | _ => simp [opMode]

section
variable (hr : r.Valid θ.a)
include hr

lemma gain_slot (s : Slot θ.a) :
    (opSlot SymIx s).On (fun m => -1 ≤ m.gain r.weight) :=
  WOp.on_sum fun j _ => (WOp.on_single (gain_opMode hr j)).smul _

lemma center_control (S : Mat 10 2) (q : WaveSlots θ) :
    (WOp.C S + q.amend).On (fun m =>
      0.01 * θ.α ^ 2 * m.depth ≤ m.gain r.weight) := by
  apply WOp.On.add
  · exact WOp.on_single (by simp)
  · exact q.gain_amend.mono fun _ h => (h r hr).2

lemma center_pos (w : View θ) :
    (w.center).On (fun m => 0 ≤ m.gain r.weight) :=
  (center_control hr _ _).mono fun _ h => le_trans (by positivity) h

lemma dcenter_neg (w v : View θ) :
    (w.dcenter v).On (fun m => -1 ≤ m.gain r.weight) := by
  apply WOp.On.sub
  · exact (center_control hr _ _).mono fun _ h =>
      le_trans (by norm_num : (-1 : ℝ) ≤ 0) (le_trans (by positivity) h)
  · refine (gain_slot hr _).mul (center_pos hr w) ?_
    intro x y m hx hy h
    rw [h.gain_eq]
    exact hx.trans (le_add_of_nonneg_right hy)

lemma dcenter_control (w v : View θ) :
    (w.dcenter v).On (fun m =>
      0.01 * θ.α ^ 2 * m.depth ≤ 2 + m.gain r.weight) := by
  apply WOp.On.sub
  · exact (center_control hr _ _).mono fun _ h => h.trans (le_add_of_nonneg_left (by norm_num))
  · refine ((gain_slot hr _).and (WOp.depth_le.mp (depth_opSlot SymIx _)))
      |>.mul (center_control hr _ _) ?_
    rintro x y m ⟨hx, hd⟩ hy h
    have d : m.depth ≤ θ.a + 2 + y.depth :=
      h.depth_le.trans (Nat.add_le_add_right hd _)
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d) (by positivity)) ?_
    rw [h.gain_eq, Nat.cast_add, mul_add, ← add_assoc]
    refine add_le_add ?_ hy
    rw [Nat.cast_add, Nat.cast_ofNat, show θ.α = common θ.a from rfl]
    karith [hx, congrArg ((common θ.a) * ·) (common_mul θ.a),
      common_small hr.large, sq_common_small hr.large]

end

lemma trim_word (hn : Deep θ n) {W : Word}
    (h : W.On (fun m => 0.01 * θ.α ^ 2 * m.depth ≤ 2 + m.gain r.weight)) :
    (W - brief n W).On (fun m => 2 * reserve θ n ≤ m.gain r.weight) := by
  rw [WOp.on_iff]
  intro m hm
  rw [WOp.coeff_sub, brief, WOp.coeff_cut]
  split
  · exact sub_self _
  · rw [sub_zero]
    apply h.eq_zero
    intro e
    have hd : n ≤ m.depth := by omega
    apply hm
    have g := le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)) e
    have l := hn.large
    unfold reserve at *
    karith [g, l]

theorem make_support : SupportAPI where
  stamp hr := stamp_bound hr
  overtone {_} _ {_} hr := overtone_used hr
  dcenter {_ _} hr {_} ha := dcenter_neg (ha.symm ▸ hr)
  trim {_} _ {_} hr {_} hn w v _ _ _ _ := ⟨
    trim_word hn ((center_control hr _ _).mono fun _ h => h.trans (le_add_of_nonneg_left (by norm_num))),
    trim_word hn (dcenter_control hr w v),
    trim_write hr hn _ _ _ _⟩

end

/-!
# Zoom to the tip

Under the alignment pattern, dilation leaves only the longitudinal
leading part of the sheared operator; with quantitative error control.
See Hc4 and V.F2.

Use Taylor's theorem along a single segment. We give book-keeping
lemmas for segments, scales, finite sums to also be used later.
-/

section
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

open scoped SmoothBranching.Weyl.Fast

open Indicial
open SmoothBranching.Ultra
open SmoothBranching.Ultra.Budget (base)
variable {a : ℕ} {r : Rates} {I K : Type}
  [Fintype I] [DecidableEq I] [NormedRing K] [NormedAlgebra ℝ K]

set_option linter.unusedSectionVars false

variable {b : Budget} {A B : Hy ℝ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G]

section
open SmoothBranching.Ultra.Extensions
variable {ι : Type} {s : Finset ι}

lemma nsSum {f : Hy (ι → ℝ)} (h : ∀ i ∈ s, f i ≲[b] A) :
    ∑ i ∈ s, f i ≲[b] A := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hn ih =>
      simp_rw [Finset.sum_insert hn]
      exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

lemma nsSumNorm {f : Hy (ι → E)} (h : ∀ i ∈ s, ‖f i‖ ≲[b] A) :
    ‖∑ i ∈ s, f i‖ ≲[b] A :=
  .norm_of_le (.of_forall (norm_sum_le ..)) (nsSum h)

lemma nsPi [Fintype ι] {f : Hy (ι → E)} (h : ∀ i, ‖f i‖ ≲[b] A) :
    ‖f‖ ≲[b] A :=
  .norm_of_le (.of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    Finset.single_le_sum (f := fun j => ‖f j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)))
    (nsSum (fun i _ => h i))

lemma nsProd {f : Hy (E × F)} (h : ‖f.1‖ ≲[b] A) (g : ‖f.2‖ ≲[b] A) :
    ‖f‖ ≲[b] A :=
  h.max g

lemma nsApply [Fintype ι] {f : Hy (ι → E)} (h : ‖f‖ ≲[b] A) (i) :
    ‖f i‖ ≲[b] A :=
  .norm_of_le (.of_forall (norm_le_pi_norm ..)) h

lemma nsNear [ProperSpace E] {x : Hy E} (h : ‖x‖ ≲[base] 1) :
    ∃ y, Near (𝓝 y) x := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp (Budget.bound_base.mp h)
  have h' : Ev (x ∈ Metric.closedBall (0 : E) C) := by
    filter_upwards [hC] with _ hx; simpa using hx
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall _ _).exists_near h'
  exact ⟨y, hy⟩

end

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma nsSMul {x : Hy ℝ} {y : Hy E} (h : x ≲[b] A) (g : ‖y‖ ≲[b] B) :
    ‖x • y‖ ≲[b] A * B := by
  simp only [norm_smul, Real.norm_eq_abs]
  exact h.abs.mul g

lemma nsMap (L : E →L[ℝ] F) {x : Hy E} (h : ‖x‖ ≲[b] A) :
    ‖L x‖ ≲[b] A :=
  .norm_of_le (.of_forall (L.le_opNorm _)) ((Budget.Bound.const _).mul_left h)

lemma nsSegment {x y : Hy E} (hy : Ev (y ∈ segment ℝ 0 x))
    (hx : ‖x‖ ≲[b] A) : ‖y‖ ≲[b] A :=
  .norm_of_le (hy.mono fun h => by
    rw [segment_eq_image'] at h
    obtain ⟨t, ht, e⟩ := h
    dsimp only at e
    rw [← e, zero_add, sub_zero, norm_smul_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2) hx

variable {n : ℕ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {f : Hy ((ι → ℝ) → E)} {x : Hy (ι → ℝ)}

lemma nsCoeff (hf : JetAt b n A f 0)
    {s : Multiset ι} (hs : s.card ≤ n) :
    ‖Taylor.coeff f s‖ ≲[b] A := by
  have hl : Ev (s.toList.length ≤ n) := .of_forall (by intro; simpa)
  exact .norm_of_le ((hf.of_le hl).cd.mono norm_pds_le) (hf.iter hl)

lemma nsRemainder
    (hf : ∀ y : Hy (ι → ℝ), Ev (y ∈ segment ℝ 0 x) →
      JetAt b (n + 1) A f y) :
    ‖f x - Taylor.cut n f x‖ ≲[b] A * ‖x‖ ^ (n + 1) := by
  obtain ⟨C, hC, -, h⟩ := jetAt_uniform b (fun y => y ∈ segment ℝ 0 x)
    (fun _ => n + 1) (fun _ => A) (fun _ => f) id hf
  refine .norm_of_le ?_
    (((hC.mul_left (.abs .rfl)).mul .rfl).mul_right (.const ((n + 1).factorial : ℝ)⁻¹))
  filter_upwards [h] with i hi
  have seg (t) (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ segment ℝ 0 x := by
    rw [segment_eq_image']; exact ⟨_, ht, by simp⟩
  rw [← div_eq_mul_inv]
  exact Taylor.norm_sub_cut_le (fun _ ht => (hi _ (seg _ ht)).1)
    (fun _ ht => le_trans (iteratedFDeriv_le_jnorm le_rfl) (hi _ (seg _ ht)).2)

end

/-! ### Dilation estimates -/

structure Dim (d : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  bound : d ≲[base] 1

namespace Dim

variable {d : Hy ℝ}

lemma mono (h : Dim d) {x y : Hy ℝ} (hx : x ≲[base] 1) (hy : y ≲[base] 1)
    (e : Ev (y ≤ x)) : d ^ x ≲[base] d ^ y := by
  by_cases hd : Ev (d ≤ 1)
  · apply Budget.Bound.of_le (h.pos.mono fun hd => Real.rpow_nonneg hd.le _)
    filter_upwards [h.pos, hd, e] with _ h hd e
    exact Real.rpow_le_rpow_of_exponent_ge h hd e
  have hu : Ev (1 ≤ d) := (ev_not.mpr hd).mono le_of_not_ge
  obtain ⟨x0, hx⟩ := nsNear (x := x) hx.abs
  obtain ⟨y0, hy⟩ := nsNear (x := y) hy.abs
  obtain ⟨d0, hd⟩ := nsNear (x := d) h.bound.abs
  have hd0 : 0 < d0 := zero_lt_one.trans_le (ge_of_tendsto hd.tendsto hu)
  exact Budget.bound_base.mpr
    ((near_bound (hd.tendsto.rpow hx.tendsto (.inl hd0.ne'))).trans
      (near_unit (hd.tendsto.rpow hy.tendsto (.inl hd0.ne')) (Real.rpow_pos_of_pos hd0 _).ne'))

lemma cheap (h : Dim d) {x : Hy ℝ} (hx : x ≲[base] 1) (e : Ev (0 ≤ x)) :
    d ^ x ≲[base] 1 := by simpa only [Real.rpow_zero] using h.mono hx (.const 0) e

lemma add (h : Dim d) {x y : Hy ℝ} : d ^ x * d ^ y ≲[b] d ^ (x + y) :=
  .of_ev_eq (h.pos.mono fun hp => (Real.rpow_add hp ..).symm)

lemma combine (h : Dim d) {x y z : Hy ℝ} (hx : x ≲[base] 1) (hy : y ≲[base] 1)
    (hz : z ≲[base] 1) (e : Ev (z ≤ x + y)) :
    d ^ x * d ^ y ≲[base] d ^ z :=
  h.add.trans (h.mono (hx.add hy) hz e)

end Dim

lemma dil_pow (hr : r.Valid a) (o t i) :
    r.dil (t - o) i = r.d o t ^ r.weight i := by
  rw [Rates.dil, Rates.d_eq, ← Real.exp_mul, mul_assoc, hr.κ_mul_weight]

lemma dil4_pow (hr : r.Valid a) (o t i) :
    r.dil4 (o - t) i = r.d o t ^ (- w4 r i) := by
  refine Fin.cases (by simp [w4]) (fun i => ?_) i
  rw [Rates.dil4_succ, Rates.dil, Rates.d_eq, ← Real.exp_mul, mul_neg, w4, tx_succ,
    mul_assoc, hr.κ_mul_weight, ← neg_mul, neg_sub]

lemma mon_dil (hr : r.Valid a) (s : Multiset (Fin 3)) (o t x) :
    Taylor.mon s (r.dil (t - o) * x) = r.d o t ^ wt r s * Taylor.mon s x := by
  rw [Taylor.mon_mul]
  congr 1
  induction s using Multiset.induction with
  | empty => simp
  | @cons i s ih => rw [Taylor.powMon_cons, dil_pow hr, ih, wt_cons, Real.rpow_add (r.d_pos ..)]

structure Zoom (a : ℕ) (r : Hy Rates) (o t : Hy ℝ) : Prop extends Dim (r.d o t) where
  valid : Ev (r.Valid a)
  upper : r.κ ≲[base] 1

namespace Zoom

section

variable {r : Hy Rates} (h : Ev (r.Valid a))
include h

lemma weight (i) : r.weight i ≲[base] 1 :=
  .of_le (h.mono fun hr => (hr.weight_pos i).le) (h.mono fun hr => hr.weight_le_one _)

lemma α (i) : r.α i ≲[base] 1 := weight h i.succ

lemma wtBound (s) : wt r s ≲[base] 1 :=
  (.trans (.of_le (h.mono fun hr => wt_nn hr s) (h.mono fun hr => wt_max hr s))
    (.const _))

lemma tagBound (k) : tag r k ≲[base] 1 :=
  (.trans (.of_le (h.mono fun hr => (tag_bounds hr k).1)
    (h.mono fun hr => (tag_bounds hr k).2)) (.const _))

lemma noSpin (hu : r.κ ≲[base] 1) : ‖r.pure‖ ≲[base] 1 := by
  have hb : ‖r.b‖ ≲[base] 1 := by
    apply nsPi
    intro i
    exact (.abs (.trans (.of_ev_eq (h.mono fun hr => (hr.κ_mul_α i).symm))
      (hu.mul_left (α h i))))
  exact hu.abs.max (hb.max (.const ‖(0 : ℝ)‖))

end

variable {r : Hy Rates} {o t : Hy ℝ} (h : Zoom a r o t) {x : Hy (V 3)}
include h

lemma dil : ‖r.dil (t - o)‖ ≲[base] r.d o t ^ r.α 0 := by
  apply nsPi
  intro i
  exact .abs (.trans (.of_ev_eq (h.valid.mono fun hr => dil_pow hr ..))
    (h.toDim.mono (weight h.valid _) (α h.valid _) (h.valid.mono fun hr => hr.weight_min _)))

lemma pos_small (hx : ‖x‖ ≲[base] 1) :
    ‖r.dil (t - o) * x‖ ≲[base] r.d o t ^ r.α 0 :=
  .norm_of_le (.of_forall (norm_mul_le ..)) (h.dil.mul_right hx)

lemma bounded (hx : ‖x‖ ≲[base] 1) :
    ‖r.dil (t - o) * x‖ ≲[base] 1 :=
  (h.pos_small hx).trans (h.toDim.cheap (α h.valid _) (h.valid.mono fun hr => (hr.α_pos _).le))

lemma mon (s) (hx : ‖x‖ ≲[base] 1) :
    Taylor.mon s (r.dil (t - o) * x) ≲[base] r.d o t ^ wt r s := by
  refine .trans (.of_ev_eq (h.valid.mono fun hr => mon_dil hr ..)) (.mul_right .rfl ?_)
  have c : ‖x‖ ^ s.card ≲[base] 1 := by simpa only [one_pow] using hx.pow s.card
  refine .trans (.of_abs_le (.of_forall ?_)) c
  intro i
  exact le_trans (Taylor.norm_mon_le ..) (le_abs_self _)

end Zoom

/-! ### Smooth-linear bounds for the shear -/

section

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma jet_linear (M : F → G → H) (hc : ContDiff ℝ ∞ (Function.uncurry M))
    (hm : ∀ z, IsLinearMap ℝ (M z))
    {x : Hy E} {f : Hy (E → F)} {g : Hy (E → G)}
    {z} (hz : Near (𝓝 z) (f x))
    (hf : JetAt b n 1 f x) (hg : JetAt b n A g x) :
    JetAt b n A (fun y => M (f y) (g y)) x := by
  let L (z) : G →L[ℝ] H := {
    (hm z).mk' _ with
    cont := hc.continuous.comp (continuous_const.prodMk continuous_id) }
  have d : ContDiff ℝ ∞ L := by
    have eq : L = fun z => fderiv ℝ (M z) 0 :=
      funext fun z => (L z).fderiv.symm
    rw [eq]; exact hc.fderiv contDiff_const (by simp)
  exact ((hf.comp_left (.of_near ((d.of_le (le_smooth n)).contDiffAt) hz) (.const _))
    |>.clm_apply hg (.const _)).mono (.mul_left .rfl .rfl)

end

lemma jet_shear {r : Hy Rates} (hr : Ev (r.Valid a)) (hu : r.κ ≲[base] 1)
    {x : Hy (V 3)} (hx : ‖x‖ ≲[base] 1)
    {l : Hy (V 3 → LC I K)} (hl : JetAt b n A l x) :
    JetAt b n A (fun y => shear r y (l y)) x := by
  let M (z : Rates × V 3) := shear (I := I) (K := K) z.1 z.2
  have hp := Zoom.noSpin hr hu
  obtain ⟨z, hz⟩ := nsNear (x := (r.pure, x)) (nsProd hp hx)
  exact jet_linear M
    (cd_app₃ shear cd_shear contDiff_fst.fst contDiff_fst.snd contDiff_snd)
    (fun _ => lin_shear ..) (f := fun y => (r.pure, y)) hz
    ((JetAt.const (b.of_bound (Budget.bound_base.mp hp))).prodMk
      (.id (b.of_bound (Budget.bound_base.mp hx)))) hl

def πb (i : Fin 4) : LC I K →L[ℝ] Matrix I I K :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..))
def πc : LC I K →L[ℝ] Matrix I I K :=
  (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..)

lemma nsLC {l : Hy (LC I K)}
    (ha : ∀ i j, ‖πa i j l‖ ≲[b] A)
    (hb : ∀ i, ‖πb i l‖ ≲[b] A)
    (hc : ‖πc l‖ ≲[b] A) :
    ‖l‖ ≲[b] A :=
  nsProd (show ‖fun i j => l.a i j‖ ≲[b] A from nsPi (fun i => nsPi (ha i)))
    (nsProd (nsPi hb) hc)

lemma leading_bound {r : Hy Rates} (hu : r.κ ≲[b] 1)
    {l : Hy (LC I K)} (hl : ‖l‖ ≲[b] A) :
    ‖l.leading r‖ ≲[b] A := by
  have hw := nsMap (πa 0 1) hl
  apply nsLC
  · intro i j
    change ‖(l.leading r).a i j‖ ≲[b] A
    simp_rw [leading_a]
    refine .norm_add ?_ ?_
    · by_cases e : 0 = i ∧ 1 = j
      · simp_rw [ite_eq_left e]; exact hw
      · simp_rw [ite_eq_right e]; exact .norm_zero_bound
    · by_cases e : 1 = i ∧ 0 = j
      · simp_rw [ite_eq_left e]; exact hw
      · simp_rw [ite_eq_right e]; exact .norm_zero_bound
  · intro i
    change ‖(Pi.single 1 (l.b 1 - (2 * r.κ * l.w) • 1) : Fin 4 → Matrix I I K) i‖ ≲[b] A
    by_cases e : i = 1
    · subst i
      simp only [Pi.single_eq_same]
      refine (nsMap (πb 1) hl).norm_sub ?_
      have hw' : l.w ≲[b] A :=
        .trans (.of_abs_le (.of_forall (le_abs_self _))) hw
      have bd : 2 * r.κ * l.w ≲[b] A :=
        ((Budget.Bound.const _).mul_left hu).mul_left hw'
      simpa only [mul_one] using nsSMul bd (.const ‖(1 : Matrix I I K)‖)
    · simp only [Pi.single_eq_of_ne e]; exact .norm_zero_bound
  · change ‖(0 : Matrix I I K)‖ ≲[b] A; exact .norm_zero_bound

/-! ## Coefficient estimate -/

namespace Zoom

variable {r : Hy Rates} {o t : Hy ℝ} (h : Zoom a r o t)
include h

/-- Estimate a tidy field under anisotropic contraction. -/
lemma component (k : Pin) (L : LC I K →L[ℝ] E) (hL : ∀ l, L l ≠ 0 → onPin l k)
    {x : Hy (V 3)} (hx : ‖x‖ ≲[base] 1)
    {f : Hy (V 3 → LC I K)}
    (hs : ∀ y : Hy (V 3), Ev (y ∈ segment ℝ 0 (r.dil (t - o) * x)) →
      JetAt base (a + 1) A f y)
    (hc : ∀ s : Multiset (Fin 3), s.card ≤ a → Ev (Tidy a s (Taylor.coeff f s))) :
    ‖r.d o t ^ (1 - tag r k) • L (f (r.dil (t - o) * x))‖ ≲[base]
      r.d o t ^ (0.47 * common a) * A := by
  let p := 0.47 * common a
  let q : Hy ℝ := p - (1 - tag r k)
  have bq : q ≲[base] 1 := (Budget.Bound.const p).sub
    ((Budget.Bound.const 1).sub (tagBound h.valid k))
  let d : Hy ℝ := r.d o t
  let y : Hy (V 3) := r.dil (t - o) * x
  have rem : ‖L (f y - Taylor.cut a f y)‖ ≲[base] d ^ q * A := by
    have g : ‖y‖ ^ (a + 1) ≲[base] d ^ q := by
      have u := (h.pos_small hx).pow (a + 1)
      refine u.trans (.trans (.of_ev_eq (h.pos.mono fun hp =>
        (Real.rpow_mul_natCast hp.le _ _).symm))
        (h.toDim.mono ((α h.valid 0).mul_right (.const _)) bq ?_))
      filter_upwards [h.valid] with _ hr
      unfold q p; rw [Nat.cast_add, Nat.cast_one]
      karith [hr.α_mul_a_add_one 0, (tag_bounds hr k).2, common_pos a]
    exact (nsMap L (nsRemainder hs)).trans
      ((Budget.Bound.mul (.rfl (x := A)) g).trans (.of_ev_eq (.of_forall (mul_comm ..))))
  have main : ‖L (Taylor.cut a f y)‖ ≲[base] d ^ q * A := by
    simp only [Taylor.cut_apply, map_sum, map_smul]
    refine nsSumNorm (f := fun s => Taylor.mon s y • L (Taylor.coeff f s)) ?_
    intro s ks
    have sc := Taylor.mem_through.mp ks
    by_cases nz : Ev (L (Taylor.coeff f s) ≠ 0)
    · refine nsSMul ((h.mon s hx).trans
        (h.toDim.mono (wtBound h.valid s) bq ?_))
        (nsMap L (nsCoeff (hs 0 (.of_forall (left_mem_segment ..))) (s := s) (sc.trans (Nat.le_succ _))))
      filter_upwards [nz, hc s sc, h.valid] with _ nz hc hr
      have g := hc.gain hr (hL _ nz)
      rw [gain_pin] at g
      unfold q p; karith [g]
    · refine .trans (.norm_ev_eq ?_) .norm_zero_bound
      filter_upwards [ev_not.mpr nz] with _ nz
      rw [not_ne_iff.mp nz, smul_zero]
  have fy : ‖L (f y)‖ ≲[base] d ^ q * A :=
    .trans (.norm_ev_eq (.of_forall (by intro; rw [map_sub, sub_add_cancel])))
      (rem.norm_add main)
  refine (nsSMul .rfl fy).trans (.of_ev_eq ?_)
  filter_upwards [h.pos] with _ hp
  change d ^ _ * (d ^ (p-_) * _) = _
  rw [← mul_assoc, ← Real.rpow_add hp, add_sub_cancel]

end Zoom

/-! ## Rescaling after shear -/

def spinUp (r : Rates) (o t : ℝ) (y : V 3) (l : LC I K) : LC I K :=
  r.d o t • l.push (j2 (r.unroll o) (tx t y))

structure Scans (k : Pin) (L : LC I K →L[ℝ] E) : Prop where
  nz (l) : L l ≠ 0 → onPin l k
  push {a : ℕ} {r : Rates} (hr : r.Valid a) (o t y l) :
    L (spinUp r o t y l) = r.d o t ^ (1 - tag r k) • L (shear r y l)
  zero (r : Rates) (l : LC I K) : tag r k ≠ 1 → L (l.leading r) = 0

lemma Scans.rescale {k : Pin} {L : LC I K →L[ℝ] E} (h : Scans k L)
    (hr : r.Valid a) (o t y l) :
    L (spinUp r o t y (l y) - (l 0).leading r) =
      r.d o t ^ (1 - tag r k) • L (low r l y) := by
  rw [map_sub, h.push hr, low, map_sub, smul_sub]
  by_cases e : tag r k = 1
  · rw [e, sub_self, Real.rpow_zero, one_smul, one_smul]
  · rw [h.zero _ _ e, smul_zero]

lemma scanA (i j) : Scans (.second i j) (πa (I := I) (K := K) i j) where
  nz _ := id
  push {a r} hr o t y l := by
    rw [spinUp, map_smul]
    change _ • ((LC.push l _).a i j) = _ • ((shear r y l).a i j)
    rw [unroll_a, shear_a, dil4_pow hr, dil4_pow hr, ← Real.rpow_add (r.d_pos ..), tag]
    rw [← neg_add, sub_eq_add_neg, Real.rpow_add (r.d_pos ..) 1, Real.rpow_one, mul_smul]; rfl
  zero r l e := by
    change (l.leading r).a i j = 0
    rw [tag] at e
    rw [leading_a, ite_eq_right, ite_eq_right, zero_add]
    · rintro ⟨rfl, rfl⟩; apply e; exact add_zero _
    · rintro ⟨rfl, rfl⟩; apply e; exact zero_add _

lemma scanB (i) : Scans (.first i) (πb (I := I) (K := K) i) where
  nz _ := id
  push {_ r} hr o t y l := by
    rw [spinUp, map_smul]
    change _ • (LC.push l _).b i = _ • (shear r y l).b i
    rw [unroll_b, shear_b, dil4_pow hr, tag, sub_eq_add_neg, Real.rpow_add (r.d_pos ..) 1, Real.rpow_one, mul_smul (r.d o t)]
  zero r l e := Pi.single_eq_of_ne (show i ≠ 1 from by rintro rfl; exact e rfl) _

lemma scanC : Scans .constant (πc (I := I) (K := K)) where
  nz _ := id
  push _ _ _ _ _ := by rw [tag, sub_zero, Real.rpow_one, spinUp, map_smul]; rfl
  zero _ _ _ := rfl

section

variable {r : Hy Rates} {o t : Hy ℝ} {x : Hy (V 3)}
lemma spin_bound (h : Zoom a r o t) (hx : ‖x‖ ≲[base] 1)
    {l : Hy (V 3 → LC I K)}
    (ht : Ev (Targets a r (fun y => (l y).a)))
    (hy : Ev (∀ᶠ y in 𝓝 0, (l y).a.IsSymm))
    (hs : ∀ y : Hy (V 3), Ev (y ∈ segment ℝ 0 (r.dil (t - o) * x)) →
      JetAt base (a + 1) A l y) :
    let y : Hy (V 3) := r.dil (t - o) * x
    ‖spinUp r o t y (l y) - (l 0).leading r‖ ≲[base]
      r.d o t ^ (0.47 * common a) * A := by
  intro y
  have s0 := hs 0 (.of_forall (left_mem_segment ..))
  have sl (v : Hy (V 3)) (hv : Ev (v ∈ segment ℝ 0 y)) :
      JetAt base (a + 1) A (low r l) v :=
    (jet_shear h.valid h.upper (nsSegment hv (h.bounded hx)) (hs v hv)).sub
      (.const (leading_bound h.upper s0.val))
  have c (s) (ks : Multiset.card s ≤ a) :
      Ev (Tidy a s (Taylor.coeff (low r l) s)) := by
    filter_upwards [h.valid, ht, hy, s0.cd] with _ hr ht hy hs
    exact tidy hr.large (Nat.le_succ _) _ ht hy hs (ks.trans (Nat.le_succ _))
  have g {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : LC I K →L[ℝ] E}
      {k} (sc : Scans k L) :
      ‖L (spinUp r o t y (l y) - (l 0).leading r)‖ ≲[base]
        r.d o t ^ (0.47 * common a) * A :=
    .trans (.norm_ev_eq (h.valid.mono fun hr => sc.rescale hr ..))
      (h.component k L sc.nz hx sl c)
  exact nsLC (fun i j => g (scanA i j)) (fun i => g (scanB i)) (g scanC)

end

/-! ### Uniform estimate -/

lemma uniformly {α : Type} {s : α → Prop} {f g : α → ℝ}
    (hg : ∀ x, s x → 0 ≤ g x)
    (h : ∀ x : Hy α, Ev (s x) → f x ≲[base] g x) :
    ∃ C > 0, ∀ x, s x → f x ≤ C * g x := by
  obtain ⟨C, hC, h⟩ := uniform s f g hg (fun _ hx => Budget.bound_base.mp (h _ hx))
  exact ⟨C + 1, by positivity, fun x hx =>
    (h x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hg x hx))⟩

set_option genInjectivity false in
structure RollTest (I K : Type) where
  r : Rates
  o : ℝ
  z : V 4
  l : V 4 → LC I K
  M : ℝ

namespace RollTest

variable (u : RollTest I K)
def t := u.z 0

def d := u.r.d u.o u.t
def x := sp u.z

def y := u.r.dil (u.t - u.o) * u.x
def slice (v) := u.l (tx u.t v)

structure OK (a : ℕ) (B : ℝ) (u : RollTest I K) : Prop where
  valid : u.r.Valid a
  upper : u.r.κ ≤ B
  scale : u.d ≤ B
  box : ‖u.x‖ ≤ B
  pattern : Pattern a u.r u.l u.t
  seg : ∀ v ∈ segment ℝ 0 u.y, ContDiffAt ℝ (a + 1 : ℕ) u.slice v ∧ jnorm (a + 1) u.slice v ≤ u.M

lemma roll_estimate (a : ℕ) (B : ℝ) : ∃ C > 0, ∀ u : RollTest I K, OK a B u →
    ‖spinUp u.r u.o u.t u.y (u.slice u.y) - (u.slice 0).leading u.r‖ ≤
      C * (u.d ^ (0.47 * common a) * u.M) := by
  apply uniformly
  · intro u h
    exact mul_nonneg (Real.rpow_nonneg (u.r.d_pos ..).le _)
      ((jnorm_nonneg ..).trans (h.seg 0 (left_mem_segment ..)).2)
  intro u hu
  have p : Ev (0 < u.d) := .of_forall (u.r.d_pos ..)
  have h : Zoom a u.r u.o u.t := {
    pos := p
    bound := .trans (.of_le (p.mono le_of_lt) (hu.mono OK.scale)) (.const B)
    valid := hu.mono OK.valid
    upper := .trans (.of_le (hu.mono fun h => h.valid.κ_pos.le) (hu.mono OK.upper)) (.const B) }
  apply spin_bound h (x := u.x) (.norm_of_le (hu.mono OK.box) (.const B)) (l := u.slice)
    (hu.mono fun h => h.pattern.toTargets)
    (hu.mono fun h => h.pattern.symm)
  intro v hv
  refine .of_bound .rfl ?_
  filter_upwards [hu, hv] with _ hu hv
  exact hu.seg _ hv

end RollTest

theorem make_roll : RollAPI where
  zLC_leading I K _ _ _ _ _ a B := by
    obtain ⟨C, hC, h⟩ := RollTest.roll_estimate (I := I) (K := K) a B
    refine ⟨C, hC, ?_⟩
    intro r hr hu l p x hx hd hp M hm
    rw [mul_assoc]
    exact h ⟨r, p, x, l, M⟩ ⟨hr, hu, hd, hx, hp, fun v hv =>
      ⟨(hm v hv).1, jnorm_le_iff.mpr (hm v hv).2⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.Build.make_support Stabilization.Branching.Cusp.Build.make_roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build
