module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Hensel
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Integral polynomials, root enumerations, and perturbing fibers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Polynomial Study

section
variable {K : Type*} [Field K] [IsAlgClosed K] {P : K[X]} {d : ℕ}

lemma roots_enum (hp : P ≠ 0) (hd : P.natDegree = d)
    (hs : ∀ x, P.eval x = 0 → (derivative P).eval x ≠ 0) :
    ∃ r : Fin d → K, Function.Injective r ∧ ∀ i, P.eval (r i) = 0 := by
  classical
  have hn : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots, ← not_lt, one_lt_rootMultiplicity_iff_isRoot hp]
    exact fun h => hs x h.1 h.2
  have hc : Fintype.card P.roots.toFinset = d := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hn,
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hd]
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
    fun i => (mem_roots hp).mp (Multiset.mem_toFinset.mp (e i).property)⟩

lemma roots_exhaust (hp : P ≠ 0) (hd : P.natDegree = d)
    {r : Fin d → K} (hr : Function.Injective r) (he : ∀ i, P.eval (r i) = 0)
    {x} (hx : P.eval x = 0) : ∃ i, r i = x := by
  classical
  have eq : Finset.univ.image r = P.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro _ h
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp h
      exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (he i))
    · rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin, ← hd,
        (IsAlgClosed.splits P).natDegree_eq_card_roots]
      apply Multiset.toFinset_card_le
  have hm := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx)
  simpa [← eq] using hm

end

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {P : K[X]} {x y : K} {c : ℝ}

lemma PolyBound.root (h : PolyBound P 1) (hm : P.Monic) (hx : P.eval x = 0) :
    ‖x‖ ≤ 1 := by
  by_contra! hn
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul,
    add_eq_zero_iff_eq_neg] at hx
  obtain hz|hd := P.natDegree.eq_zero_or_pos
  · simp [hz] at hx
  have lt := pow_lt_pow_right₀ hn (Nat.sub_lt hd zero_lt_one)
  refine not_le.mpr lt ?_
  rw [← norm_pow, ← norm_neg (x ^ P.natDegree), ← hx]
  refine Ultra.sum (by positivity) (fun i hi => Ultra.left (h _) ?_)
  rw [norm_pow]
  exact pow_le_pow_right₀ hn.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))

lemma PolyBound.sep (h : PolyBound P 1) (hm : P.Monic)
    (hx : P.eval x = 0) (hy : P.eval y = 0) (hne : x ≠ y) :
    ‖(derivative P).eval y‖ ≤ dist x y := by
  by_contra! hn
  have hp := dist_pos.mpr hne
  have hd := h.dist_eval_eq (h.root hm hx) (h.root hm hy) (by rwa [one_mul])
  rw [hx, hy, dist_self] at hd
  exact (mul_pos (hp.trans hn) hp).ne hd

def PolyBound₂ (F : Polynomial K[X]) (c : ℝ) : Prop :=
  ∀ i, PolyBound (F.coeff i) c

namespace PolyBound₂

variable {F : Polynomial K[X]} {x' z : K}

lemma base (h : PolyBound₂ F c) (hx : ‖x‖ ≤ 1) : PolyBound (baseEval F x) c := by
  intro i
  simpa [baseEval] using (h i).eval hx

lemma eval (h : PolyBound₂ F c) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(baseEval F x).eval y‖ ≤ c :=
  (h.base hx).eval hy

lemma base_sub (h : PolyBound₂ F c) (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) :
    PolyBound (baseEval F x - baseEval F x') (c * dist x x') := by
  intro i
  simpa [baseEval, dist_eq_norm] using (h i).dist_eval hx hx'

lemma start (h : PolyBound₂ F 1) (hm : F.Monic) (hx : ‖x‖ ≤ 1)
    (hy : (baseEval F x).eval y = 0)
    {d r : ℝ} (hd : d ≤ ‖(derivative (baseEval F x)).eval y‖)
    (hr : 0 ≤ r) (hrd : r < d) (he : dist x' x ≤ r * d) :
    HenselData (baseEval F x') y d r := by
  have by' := (h.base hx).root (hm.map _) hy
  have sd := hd.trans ((h.base hx).deriv.eval by')
  have sr := mul_le_of_le_one_right hr sd
  have hx' := Ultra.via (he.trans (sr.trans (hrd.le.trans sd))) hx
  have hb := h.base_sub hx' hx
  rw [one_mul] at hb
  refine ⟨h.base hx', by', hr, hrd, ?_, ?_⟩
  · refine hd.trans_eq (Ultra.norm_eq ?_).symm
    rw [dist_eq_norm, ← eval_sub, ← map_sub]
    exact (hb.deriv.eval by').trans_lt ((he.trans sr).trans_lt (hrd.trans_le hd))
  · have := hb.eval by'
    rw [eval_sub, hy, sub_zero] at this
    exact this.trans he

end PolyBound₂

section
omit [IsUltrametricDist K]

lemma polyBound_exists (P : K[X]) : ∃ c, PolyBound P c := by
  refine ⟨∑ i ∈ P.support, ‖P.coeff i‖, fun i => ?_⟩
  by_cases hi : P.coeff i = 0
  · rw [hi, norm_zero]
    positivity
  exact Finset.single_le_sum (f := fun i => ‖P.coeff i‖) (fun _ _ => norm_nonneg _)
    (mem_support_iff.mpr hi)

lemma polyBound₂_exists (F : Polynomial K[X]) : ∃ c, PolyBound₂ F c := by
  choose C h using fun i => polyBound_exists (F.coeff i)
  refine ⟨∑ i ∈ F.support, C i, fun i j => ?_⟩
  by_cases hi : F.coeff i = 0
  · rw [hi, coeff_zero, norm_zero]
    exact Finset.sum_nonneg (fun i _ => (h i).nonneg)
  exact (h i j).trans (Finset.single_le_sum (fun k _ => (h k).nonneg)
    (mem_support_iff.mpr hi))

lemma normalize_pair (P Q : Polynomial K[X]) :
    ∃ a : K, a ≠ 0 ∧ PolyBound₂ (C (C a) * P) 1 ∧ PolyBound₂ (C (C a) * Q) 1 := by
  obtain ⟨M,hM⟩ := polyBound₂_exists P
  obtain ⟨N,hN⟩ := polyBound₂_exists Q
  obtain ⟨x,hx⟩ := NormedField.exists_lt_norm K (max M N)
  have xp := ((hM 0).nonneg.trans (le_max_left _ _)).trans_lt hx
  refine ⟨x⁻¹, inv_ne_zero (norm_pos_iff.mp xp), fun i j => ?_, fun i j => ?_⟩ <;>
    rw [coeff_C_mul, coeff_C_mul, norm_mul, norm_inv, inv_mul_le_iff₀ xp, mul_one]
  · exact (hM i j).trans ((le_max_left ..).trans hx.le)
  · exact (hN i j).trans ((le_max_right ..).trans hx.le)

lemma baseEval_scale (P : Polynomial K[X]) (x y a : K) :
    (baseEval (C (C a) * P) x).eval y = a * (baseEval P x).eval y := by
  simp [baseEval]

end

variable {Ω : Type*} (A : Arena K Ω)

omit [IsUltrametricDist K] in
lemma Arena.reg_eval₂ (P : Polynomial K[X]) {f g} (hf : A.Reg f) (hg : A.Reg g) :
    A.Reg (fun x => (baseEval P (f x)).eval (g x)) := by
  refine A.reg_eval ?_ (fun _ => natDegree_map_le) hg
  intro i
  simpa [baseEval] using A.poly_eval hf (P.coeff i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
