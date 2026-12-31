module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraBasic

/-!
# Digit evaluation at held bits
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spectrum

open Reading DigitRing

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {N L : Type} {holds : Book N → Set L → Prop} (S : Spectrum p holds)
local notation "R" => AinfC p

variable [DigitLaws] {t : ℝ} {x : L → X} (hx : Bits holds (0,t) x)
include hx

omit [Finite X] in
private lemma disjoint_union {u v : Set X} (h : Disjoint u v) :
    S.digitBit t (x ⁻¹' (u ∪ v)) = S.digitBit t (x ⁻¹' u) + S.digitBit t (x ⁻¹' v) := by
  have h₁ := (S.digitBit_inter (hx u) (hx v)).symm
  rw [← Set.preimage_inter,h.inter_eq, Set.preimage_empty, S.digitBit_empty] at h₁
  have h₂ := S.digitBit_inter (hx (uᶜ)) (hx (vᶜ))
  rw [← Set.preimage_inter, ← Set.compl_union, Set.preimage_compl, Set.preimage_compl,
    Set.preimage_compl, S.digitBit_compl (hx _), S.digitBit_compl (hx _),
    S.digitBit_compl (hx _), sub_mul, one_mul, mul_sub, mul_one,h₁] at h₂
  exact sub_right_inj.mp (h₂.trans (by abel))

private lemma indicator (u : Set X) :
    S.evalDigit t x (u.indicator 1) = S.digitBit t (x ⁻¹' u) := by
  classical
  have h : ∀ s : Finset X,
      ∑ i ∈ s, S.weigh t x i = S.digitBit t (x ⁻¹' (s : Set X)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, Finset.coe_insert, Set.insert_eq,
        S.disjoint_union hx (by simpa)]
      rfl
  let := Fintype.ofFinite X
  rw [evalDigit_apply,finsum_eq_sum_of_fintype]
  simpa [Set.indicator, Finset.sum_filter] using h {i | i ∈ u}

private lemma comp {Y : Type} [Finite Y] (f : X → Y) (y : Y → R) :
    S.evalDigit t (f ∘ x) y = S.evalDigit t x (y ∘ f) := by
  classical
  let := Fintype.ofFinite Y
  have e : y ∘ f = ∑ i, y i • ((f ⁻¹' {i}).indicator (1 : X → R)) := by
    ext j
    simp [Finset.sum_apply, Set.indicator]
  rw [evalDigit_apply, finsum_eq_sum_of_fintype, e, map_sum]
  simp_rw [map_smul, S.indicator hx]
  rfl

private lemma const (c : R) :
    S.evalDigit t x (fun _ => c) = algebraMap _ _ c := by
  have one : S.evalDigit t x 1 = 1 := by simpa using S.indicator hx Set.univ
  rw [show (fun _ : X => c) = c • (1 : X → R) by ext; simp,
    map_smul,one,Algebra.smul_def,mul_one]

open Classical in
omit [Finite X] in
private lemma weigh_mul (i j : X) :
    S.weigh t x i * S.weigh t x j = if i = j then S.weigh t x i else 0 := by
  unfold weigh
  rw [← S.digitBit_inter (hx _) (hx _)]
  split
  · subst j; rw [Set.inter_self]
  · rw [← Set.preimage_inter,(show Disjoint ({i} : Set X) {j} by simpa).inter_eq]
    simp

private lemma mul (y y' : X → R) :
    S.evalDigit t x (y * y') = S.evalDigit t x y * S.evalDigit t x y' := by
  classical
  let := Fintype.ofFinite X
  simp_rw [evalDigit_apply, finsum_eq_sum_of_fintype]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.mul_sum, S.weigh_mul hx, mul_smul]
  exact smul_comm ..

omit hx in
theorem evalLaws : S.EvalLaws where
  evalDigit_const hx := S.const hx
  evalDigit_comp hx := S.comp hx
  evalDigit_indicator hx := S.indicator hx
  evalDigit_mul hx := S.mul hx
  evalDigit_phi hx i y := by
    rename_i X _ _ _
    let := Fintype.ofFinite X
    simp_rw [evalDigit_apply,finsum_eq_sum_of_fintype,map_sum,weigh,Algebra.smul_def,
      map_mul,phi_algebraMap,S.phi_digitBit _ (hx _)]
    rfl
  evalDigit_ghost hx i y := by
    rename_i X _ _ _
    let := Fintype.ofFinite X
    simp_rw [evalDigit_apply,signal_def,finsum_eq_sum_of_fintype,map_sum,weigh,
      Algebra.smul_def,map_mul,ghost_algebraMap,S.ghost_digitBit _ (hx _)]

lemma evalDigit_rel {s} (hs : Bits holds (0,s) x) (a) (y : X → R) :
    S.digitRel a (S.evalDigit s x y) (S.evalDigit t x y) := by
  let := Fintype.ofFinite X
  simp_rw [evalDigit_apply,finsum_eq_sum_of_fintype]
  exact S.digitRel_sum a _ fun _ _ => (S.digitRel_bit a (hs _) (hx _)).smul _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spectrum
