module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCut

/-!
# Tools for profile estimates and copying
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open DigitRing MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace DigitRing

lemma ofReal_le_by_lt {x : ℝ≥0∞} {b : ℝ}
    (h : ∀ c, 0 < c → c < b → ENNReal.ofReal c ≤ x) :
    ENNReal.ofReal b ≤ x := by
  by_contra! hx
  obtain ⟨c,_,hc,hb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
  exact hc.not_ge (h c (ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hc))
    (lt_of_not_ge fun h' => hb.not_ge (ENNReal.ofReal_le_ofReal h')))

lemma ofReal_lt_by_le {x : ℝ≥0∞} {b c : ℝ}
    (hc : 0 ≤ c) (h : c < b) (hb : ENNReal.ofReal b ≤ x) :
    ENNReal.ofReal c < x :=
  ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc).mpr h).trans_le hb

end DigitRing

namespace DigitCutData

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
variable {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (S : DigitCutData p E A)
local notation "R" => DigitRing p A
local notation "P" => S.digitCuts

variable {k : ℕ}

lemma le_depth_proj_of_forall [S.LocalLaws] {x : R} {c : Cell E} {b : ℝ≥0∞}
    (h : ∀ q ∈ c, b ≤ S.digitProfile k x q) :
    b ≤ depth k ((P).proj c x) :=
  S.digit_glue (.of_forall h) (h 0)

variable [S.CutsLaws] [DigitRing.Laws p A]

lemma ofReal_le_digitProfile_phi_zpow (i : ℤ) (x : R) (q : E) (b : ℝ) :
    ENNReal.ofReal (((p : ℝ)^i) * b) ≤ S.digitProfile k ((phi ^ i) x) (((p : ℝ)^i) • q) ↔
      ENNReal.ofReal b ≤ S.digitProfile k x q := by
  have hi : 0 < (p : ℝ)^i := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [S.digitProfile_phi_zpow, ENNReal.ofReal_mul hi.le,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hi).ne' ENNReal.ofReal_ne_top]

lemma grade_proj [S.LocalLaws] {x : R} {c : Cell E} {b : ℝ}
    (h : ∀ k q, q ∈ c → ENNReal.ofReal b ≤ S.digitProfile k x q) :
    Grade (S.cuts.proj c (theta x)) b := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k,hk⟩ := exists_nat_gt (b / Real.log p)
  rw [← S.theta_proj]
  exact grade_theta k ((div_lt_iff₀ (Real.log_pos hp)).mp hk).le
    (S.le_depth_proj_of_forall (h k))

lemma profile_gain [S.LocalLaws] {x : R} {c : Cell E} {q : E} {b : ℝ}
    (hq : q ∈ c)
    (hg : Grade (S.cuts.proj c (theta x)) b)
    (h : ∀ k z, z ∈ c → ENNReal.ofReal (b - Real.log p) ≤ S.digitProfile k x z) :
    ENNReal.ofReal b ≤ S.digitProfile 1 x q := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k,hk⟩ := exists_nat_gt (b / Real.log p)
  rw [← S.theta_proj] at hg
  exact (depth_gain k ((div_lt_iff₀ (Real.log_pos hp)).mp hk).le hg
    (S.le_depth_proj_of_forall (h k))).trans (S.depth_le_digitProfile _ _ hq)

end DigitCutData

namespace DigitRing

lemma exists_smaller_zpow_mul {p a b : ℝ} (hp : 1 < p) (hb : 0 < b) :
    ∃ i : ℤ, p^i * a < b := by
  have hp' : 0 < p := zero_lt_one.trans hp
  by_cases ha : 0 < a
  · obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hb ha) (inv_lt_one_of_one_lt₀ hp)
    exact ⟨-(n : ℤ), by rw [zpow_neg, zpow_natCast, ← inv_pow]; exact (lt_div_iff₀ ha).mp hn⟩
  · exact ⟨0, by rw [zpow_zero, one_mul]; exact (not_lt.mp ha).trans_lt hb⟩

end DigitRing

namespace Spectrum

variable {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
  (S : Spectrum p holds)
variable {t : ℝ} (a : Apt N)
local notation "R" => DigitRing p (S.A t)
local notation "P" => S.digitCuts t a

local notation "D" => S.cutData t a

variable [DigitRing.Laws p (S.A t)] [(S.cutData t a).Laws]

lemma bit_forward_small {v : Plane} {u : Set L} (hu : holds (0,t) u)
    (hv : holds (a.atTime t v) u)
    (q : Plane) (hq : (p:ℝ) * ⟪v,q⟫ < Real.log p) :
    ENNReal.ofReal ⟪v,q⟫ ≤ S.digitProfile a 1 (S.digitBit t u) q := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pp : 0 < (p : ℝ) := zero_lt_one.trans hp
  refine ofReal_le_by_lt fun r hr hq' => ?_
  have pos := hr.trans hq'
  have hi : ⟪v,q⟫ < (p : ℝ)*⟪v,q⟫ := lt_mul_of_one_lt_left pos hp
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hq' ((div_lt_iff₀' pp).mpr hi))
  have hb₁ := (le_max_left ..).trans_lt hb
  have bp := hr.trans hb₁
  have pb := mul_pos pp bp
  let c := Cell.halfCell (-v) (-b) (neg_ne_zero.mpr bp.ne') ⊓
    Cell.halfCell v ((p : ℝ)*b) pb.ne'
  have eq (z : Plane) : z ∈ c ↔ ⟪v,z⟫ ∈ Set.Ioo b (p*b) := by
    rw [Cell.mem_inf, Cell.mem_halfCell, Cell.mem_halfCell,
      inner_neg_left, neg_lt_neg_iff, Set.mem_Ioo]
  apply (D).profile_gain (c := c)
  · exact (eq _).mpr ⟨hb', (div_lt_iff₀' pp).mp ((le_max_right ..).trans_lt hb)⟩
  · rw [S.theta_digitBit hu]
    exact S.copied hu hv bp ((mul_lt_mul_of_pos_left hb' pp).trans hq)
      (fun _ => (eq _).mp) (fun _ hz => (hb₁.trans ((eq _).mp hz).1).le)
  · intro k z _
    rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (hq'.trans (hi.trans hq)).le)]
    exact bot_le

lemma bit_copy_iff {v : Plane} {u : Set L} (hu : holds (0,t) u) :
    holds (a.atTime t v) u ↔
      ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤ S.digitProfile a 1 (S.digitBit t u) q := by
  constructor
  · intro hv q
    have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨i, hi⟩ := exists_smaller_zpow_mul (a := p * ⟪v,q⟫) hp (Real.log_pos hp)
    rw [← (D).ofReal_le_digitProfile_phi_zpow i, S.phi_digitBit _ hu,
      ← real_inner_smul_right]
    apply S.bit_forward_small a hu hv
    rw [real_inner_smul_right, mul_left_comm]
    exact hi
  · intro h
    have hf := (D).profile_of_idem (S.digitBit_isIdempotentElem hu) h
    refine S.copy hu (fun c r hw => ?_)
    rw [← S.theta_digitBit hu]
    exact (D).grade_proj fun k q hq => (ENNReal.ofReal_le_ofReal (hw q hq)).trans (hf k q)

end Spectrum

namespace CellCuts

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A : Type*} [CommRing A]
open Cell

lemma proj_half_add (P : CellCuts E A) (v : E) {r : ℝ} (hr : r ≠ 0) (x : A) :
    P.proj (halfCell v r hr) x +
      P.proj (halfCell (-v) (-r) (neg_ne_zero.mpr hr)) x = x := by
  simpa using P.sum_proj (subdivision_inf_halfCell (c := ⊤) (v := v) hr) x

lemma proj_half_eq_of_transfer (P Q : CellCuts E A) (v w : E) {r : ℝ} (hr : r ≠ 0)
    (hp : ∀ z, P.On (halfCell v r hr) z → Q.On (halfCell w r hr) z)
    (hn : ∀ z, P.On (halfCell (-v) (-r) (neg_ne_zero.mpr hr)) z →
      Q.On (halfCell (-w) (-r) (neg_ne_zero.mpr hr)) z)
    (x : A) :
    P.proj (halfCell v r hr) x = Q.proj (halfCell w r hr) x := by
  have h := congrArg (Q.proj (halfCell w r hr)) (P.proj_half_add v hr x)
  have h' := Q.proj_half_add w hr (P.proj (halfCell (-v) (-r) (neg_ne_zero.mpr hr)) x)
  rw [(hn _ (P.on_proj ..)).proj_eq, add_eq_right] at h'
  rwa [map_add, h', add_zero, (hp _ (P.on_proj ..)).proj_eq] at h

end CellCuts

namespace Spectrum

variable {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
  (S : Spectrum p holds)
variable {t : ℝ}

lemma proj_half_eq {a b : Apt N} {v w : Plane} {r : ℝ} (hr : r ≠ 0)
    (hp : a.site v = b.site w) (hn : a.site (-v) = b.site (-w)) (x : S.A t) :
    (S.cuts t a).proj (Cell.halfCell v r hr) x =
      (S.cuts t b).proj (Cell.halfCell w r hr) x :=
  CellCuts.proj_half_eq_of_transfer _ _ _ _ hr
    (fun z => (S.half_iff hp z).mp) (fun z => (S.half_iff hn z).mp) x

lemma digitProj_half_eq {a b : Apt N} {v w : Plane} {r : ℝ} (hr : r ≠ 0)
    [(S.cutData t a).CutsLaws] [(S.cutData t b).CutsLaws] [DigitRing.Laws p (S.A t)]
    (hp : a.site v = b.site w) (hn : a.site (-v) = b.site (-w)) (x : DigitRing p (S.A t)) :
    (S.digitCuts t a).proj (Cell.halfCell v r hr) x =
      (S.digitCuts t b).proj (Cell.halfCell w r hr) x :=
  CellCuts.proj_half_eq_of_transfer _ _ _ _ hr
    (fun z => (S.digit_half_iff _ hp z).mp) (fun z => (S.digit_half_iff _ hn z).mp) x

end Spectrum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
