module

import Mathlib.Topology.MetricSpace.Contracting
public import OAI.ArithmeticGeometry.Langlands.FF.Scalar
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates
public import OAI.ArithmeticGeometry.Langlands.FF.B.Topology
public import OAI.ArithmeticGeometry.Langlands.FF.Witt

/-!
# Fixed elements in annulus ring
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Build

open NumberTheory.Langlands

open Filter Topology
open B

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable [Estimates]

lemma approx_s (x : B p R .allPlus) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ (S : Finset ℤ) (a : ℤ → R),
      (∀ i ∈ S, ‖a i‖ ≤ 1 ∧
        gauss s ((p : ℚ_[p]) ^ i • teich p .allPlus (a i)) ≤ gauss s x) ∧
      gauss s (x - ∑ i ∈ S, (p : ℚ_[p]) ^ i • teich p .allPlus (a i)) < ε := by
  let I := Region.plusTail s hs
  let r := res p R I.le_allPlus
  have norm (z) : ‖r z‖ = gauss s z := (norm_plusTail _).trans (gauss_res (le_refl s) _)
  obtain ⟨S, a, h, ha⟩ := exists_approx_bounded (r x) hε
  have eq (i) (hi : i ∈ S) : r ((p : ℚ_[p]) ^ i • teich p .allPlus (a i)) =
      (p : ℚ_[p]) ^ i • teich p I (a i) :=
    (map_smul ..).trans (congrArg _ (res_teich _ fun _ => (h i hi).1 trivial))

  refine ⟨S, a, fun i hi => ⟨(h i hi).1 trivial, ?_⟩, ?_⟩
  · rw [← norm, ← norm x, eq i hi]
    exact (h i hi).2
  · rwa [← norm, map_sub, map_sum, Finset.sum_congr rfl eq]

omit [Estimates] in
lemma frob_pow_teich (a : R) (ha : ‖a‖ ≤ 1) (n : ℕ) :
    (frob p R ^ n) (teich p .allPlus a) = teich p .allPlus (a ^ (p ^ n)) := by
  rw [← zpow_natCast, frob_zpow_apply, phi_teich _ (fun _ => ha), zpow_natCast]
  congr 1
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ, pow_mul, ← ih]
    rfl

variable {F : Type} [NormedField F] [CompleteSpace F]
  [IsUltrametricDist F] [CharP F p] [PerfectRing F p]
variable {n : ℕ}

local notation "τ" => teich p Region.allPlus (R := F)

omit [Estimates] [CompleteSpace F] in
private lemma gteich (a : F) (ha : ‖a‖ ≤ 1) :
    gauss 1 (τ a) = ‖a‖ :=
  (gauss_teich (Region.mem_allPlus.mpr one_pos) _ (fun _ => ha)).trans (Real.rpow_one _)

omit [CompleteSpace F] in
private lemma near_digit (hn : 0 < n) (x : B p F .allPlus) (hx : (frob p F ^ n) x = x)
    (h : gauss 1 x ≤ 1) :
    ∃ a : F, ‖a‖ ≤ 1 ∧ gauss 1 (x - τ a) ≤ (p : ℝ)⁻¹ := by
  have hp := inv_pos.mpr (p_pos p)
  have hp' := inv_lt_one_of_one_lt₀ (one_lt_p p)
  obtain ⟨S, a, ha, h'⟩ := approx_s x one_pos hp
  let d (i : ℤ) := (p : ℚ_[p]) ^ i • τ (a i)
  let φ := frob p F ^ n

  have e : gauss 1 (x - ∑ i ∈ S, φ (d i)) ≤ (p : ℝ)⁻¹ := by
    rw [← map_sum, ← hx, ← map_sub]
    exact (gauss_frob_pow_le one_pos ..).trans h'.le
  have tiny (i) (hi : i ∈ S) (hi0 : i ≠ 0) : gauss 1 (φ (d i)) ≤ (p : ℝ)⁻¹ := by
    obtain ⟨ha1,hd⟩ := ha i hi
    rw [gauss_smul, norm_zpow, Padic.norm_p, gteich _ ha1] at hd
    unfold φ d
    have hu : ‖a i ^ (p ^ n)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ha1
    rw [map_smul, frob_pow_teich _ ha1, gauss_smul, norm_zpow, Padic.norm_p, gteich _ hu]
    rcases lt_or_gt_of_ne hi0 with hi' | hi'
    · have h1 : ‖a i‖ ≤ (p : ℝ)⁻¹ := by
        rw [← one_div, le_div_iff₀' (p_pos p)]
        refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hd.trans h)
        simpa using zpow_le_zpow_right_of_le_one₀ hp hp'.le (show i ≤ -1 by omega)
      have h2 : 2 ≤ p ^ n := pow_le_pow_right₀ (Fact.out : p.Prime).one_lt.le hn
        |>.trans' (by simpa using (Fact.out : p.Prime).two_le)

      rw [norm_pow]
      refine (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg _) ha1 h2) (zpow_pos hp _).le).trans ?_
      rw [sq, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hd.trans h) (norm_nonneg _)).trans (by simpa)
    · refine (mul_le_of_le_one_right (zpow_pos hp _).le hu).trans ?_
      simpa using zpow_le_zpow_right_of_le_one₀ hp hp'.le (show 1 ≤ i by omega)
  by_cases z : 0 ∈ S
  · have h0 := (ha 0 z).1
    refine ⟨a 0 ^ (p ^ n), by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h0, ?_⟩
    have eq : φ (d 0) = τ ((a 0) ^ (p ^ n)) := by
      simpa [φ, d] using frob_pow_teich (a 0) h0 n
    rw [← eq, ← sub_add_cancel x (∑ i ∈ S, φ (d i)), add_sub_assoc]
    refine (gauss_add ..).trans (max_le e ?_)
    rw [← Finset.sum_erase_eq_sub (f := fun i => φ (d i)) z]
    exact gauss_sum_le hp.le fun i hi => tiny i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1
  · refine ⟨0, by simp, ?_⟩
    rw [teich_zero, sub_zero, ← sub_add_cancel x (∑ i ∈ S, φ (d i))]
    exact (gauss_add ..).trans (max_le e (gauss_sum_le hp.le fun i hi => tiny i hi (by grind)))

private lemma fixed_digit (hn : 0 < n) (x : B p F .allPlus) (hx : (frob p F ^ n) x = x)
    (h : gauss 1 x ≤ 1) :
    ∃ a : F, ‖a‖ ≤ 1 ∧ gauss 1 (x - τ a) ≤ (p : ℝ)⁻¹ ∧ a ^ (p ^ n) = a := by
  let c : NNReal := ⟨(p : ℝ)⁻¹, (inv_pos.mpr (p_pos p)).le⟩
  let s := {a : F | ‖a‖ ≤ 1} ∩ {a | gauss 1 (x - τ a) ≤ (p : ℝ)⁻¹}
  have hs : IsClosed s :=
    (isClosed_le continuous_norm continuous_const).inter (isClosed_le
      ((continuous_gauss _).comp (continuous_const.sub continuous_teich)) continuous_const)
  have hs' : Set.MapsTo (fun a => a ^ (p ^ n)) s s := by
    intro a ha
    refine ⟨(norm_pow ..).trans_le (pow_le_one₀ (norm_nonneg _) ha.1), ?_⟩
    change gauss 1 (x - τ (a ^ (p ^ n))) ≤ _
    rw [← frob_pow_teich a ha.1, ← hx, ← map_sub]
    exact (gauss_frob_pow_le one_pos ..).trans ha.2
  obtain ⟨a,ha⟩ := near_digit hn x hx h
  refine (ContractingWith.exists_fixedPoint' (K := c) hs.isComplete hs'
    ⟨(NNReal.coe_lt_coe.mp (inv_lt_one_of_one_lt₀ (one_lt_p p))),
      LipschitzWith.of_dist_le_mul ?_⟩ (show a ∈ s from ha) (edist_ne_top _ _)).imp
    (fun _ h => ⟨h.1.1,h.1.2,h.2.1⟩)

  rintro ⟨y,hy⟩ ⟨z,hz⟩
  change dist (y ^ (p ^ n)) (z ^ (p ^ n)) ≤ (p : ℝ)⁻¹ * dist y z
  rw [dist_eq_norm, dist_eq_norm, ← sub_pow_char_pow, norm_pow]
  have h1 : ‖y-z‖ ≤ 1 := by
    rw [← dist_eq_norm]
    refine (dist_triangle_max y 0 z).trans ?_
    rw [dist_zero_right, dist_zero_left]
    exact max_le hy.1 hz.1
  have h2 : 2 ≤ p ^ n := Nat.succ_le_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne')
  refine (pow_le_pow_of_le_one (norm_nonneg _) h1 h2).trans ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have e := gauss_sub_teich_add_le (p := p) (Region.mem_allPlus.mpr one_pos) (y-z) z
    (fun _ => h1) (fun _ => hz.1)
  rw [sub_add_cancel, Real.rpow_one, Real.rpow_one] at e
  rw [← gteich (p := p) _ h1,
    show τ (y-z) = ((x - τ z) - (x - τ y)) - (τ y - (τ (y-z) + τ z)) by abel]
  exact (gauss_sub ..).trans (max_le
    ((gauss_sub ..).trans (max_le hz.2 hy.2))
    (e.trans (mul_le_of_le_one_right c.coe_nonneg (max_le h1 hz.1))))

open Polynomial in
theorem fixed_pow (hn : 0 < n) (x : B p F .allPlus) (hx : (frob p F ^ n) x = x) :
    x ∈ Submodule.span ℚ_[p] (τ '' {a : F | a ^ (p ^ n) = a}) := by
  let M := Submodule.span ℚ_[p] (τ '' {a : F | a ^ (p ^ n) = a})
  let r := res p F Region.unit.le_allPlus
  have cl : IsClosed (M.map r.toLinearMap : Set (B p F .unit)) := by
    have hfin : {a : F | a ^ (p ^ n) = a}.Finite := by
      have e : (X ^ (p ^ n) - X : F[X]) ≠ 0 := by
        rw [sub_ne_zero]
        apply ne_of_apply_ne natDegree
        simpa using (one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne').ne'
      apply (finite_setOfPred_isRoot e).subset
      intro a ha
      simpa [IsRoot, sub_eq_zero] using ha
    have : FiniteDimensional ℚ_[p] M := .span_of_finite _ (hfin.image _)
    exact Submodule.closed_of_finiteDimensional _
  have hp := inv_pos.mpr (p_pos p)
  have hp₁ := inv_lt_one_of_one_lt₀ (one_lt_p p)
  have hp' : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have approx (m : ℕ) (x : B p F .allPlus) (hx : (frob p F ^ n) x = x) (h : gauss 1 x ≤ 1) :
      ∃ y ∈ M, gauss 1 (x-y) ≤ (p : ℝ)⁻¹ ^ m := by

    induction m generalizing x with
    | zero => exact ⟨0, M.zero_mem, by simpa⟩
    | succ m ih =>
      obtain ⟨a, ha, h1, h2⟩ := fixed_digit hn x hx h
      obtain ⟨y, hy, hy'⟩ := ih ((p : ℚ_[p])⁻¹ • (x - τ a))
        (by rw [map_smul, map_sub, hx, frob_pow_teich _ ha, h2])
        (by rw [gauss_smul, norm_inv, Padic.norm_p, inv_mul_le_iff₀ hp, mul_one]; exact h1)
      refine ⟨τ a + (p : ℚ_[p]) • y, M.add_mem
        (Submodule.subset_span ⟨a,h2,rfl⟩) (M.smul_mem _ hy), ?_⟩
      rw [← sub_sub, ← smul_inv_smul₀ hp' (x - τ a), ← smul_sub, gauss_smul, Padic.norm_p, pow_succ']
      exact mul_le_mul_of_nonneg_left hy' hp.le
  obtain ⟨m,hm⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp₁ |>.mul_const (gauss 1 x)
    |>.eventually (gt_mem_nhds (show 0 * gauss 1 x < 1 by simp))).exists
  let c := (p : ℚ_[p]) ^ m
  have mem : r (c • x) ∈ M.map r.toLinearMap := by
    refine cl.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε hp₁

    obtain ⟨y,hy,hy'⟩ := approx n (c • x) (by rw [map_smul, hx])
      (by unfold c; rw [gauss_smul, norm_pow, Padic.norm_p]; exact le_of_lt hm)
    refine ⟨r y, ⟨y,hy,rfl⟩, ?_⟩
    unfold r; rw [dist_eq_norm, ← map_sub, norm_unit, gauss_res (by simp)]
    exact hy'.trans_lt hn
  obtain ⟨y,hy,h⟩ := mem
  rw [← inv_smul_smul₀ (show c ≠ 0 from pow_ne_zero _ hp') x,
    ← res_injective Region.unit.le_allPlus (show r y = _ from h)]
  exact M.smul_mem _ hy

theorem fixed [WittData] (x : B p F .allPlus) (hx : frob p F x = x) :
    ∃ c : ℚ_[p], algebraMap _ _ c = x := by
  let l := Algebra.linearMap ℚ_[p] (B p F .allPlus)
  change x ∈ LinearMap.range l
  have h := fixed_pow Nat.one_pos x (by rwa [pow_one])
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨a, ha, rfl⟩
  let z : ZMod p →+* unitBall F := ZMod.castHom (dvd_refl p) _
  let i := (unitBall F).subtype.comp z
  obtain ⟨b,hb⟩ : a ∈ i.fieldRange :=
    bot_le (a := i.fieldRange) ((Subfield.mem_bot_iff_pow_eq_self F p).mpr (by simpa using ha))
  let c := (Witt.padicCoeff p).symm (WittVector.teichmuller p b)
  refine ⟨(c : ℚ_[p]), (ofWitt_algebraMap c).symm.trans ?_⟩
  change ofWitt p F .allPlus (WittVector.map z (Witt.padicCoeff p c)) = τ a
  rw [show Witt.padicCoeff p c = _ from (Witt.padicCoeff p).apply_symm_apply _,
    WittVector.map_teichmuller, ofWitt_teichmuller, ← hb]
  rfl

end OAI.ArithmeticGeometry.Langlands.FF.Build
