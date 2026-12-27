module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.DiagLemmas


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport
open SharedCat MeasureTheory
open scoped BigOperators

/-- Height and comparison threshold. -/
structure Cut where
  h : ℝ
  t : ℝ
  abs_le : |t| ≤ h

/-- On each side, a test quotient specified by its kernel, varying
monotonically in detection threshold. -/
abbrev Test (ι X : Type*) [Preorder X] := ι → (ℝᵒᵈ →o X)

variable {ι X : Type*} [Lattice X]

def readTest (K : Test ι X) (i : ι) (s : ℝ) := K i (OrderDual.toDual s)

theorem readTest_inf (K L : Test ι X) (i : ι) (s : ℝ) :
    readTest (K ⊓ L) i s = readTest K i s ⊓ readTest L i s := rfl

theorem readTest_anti (K : Test ι X) (i : ι) : Antitone (readTest K i) :=
  fun _ _ h => (K i).monotone h

theorem test_ext {K L : Test ι X} (h : ∀ i s, readTest K i s = readTest L i s) : K = L := by
  ext i s
  exact h i s

theorem test_le {K L : Test ι X} :
    K ≤ L ↔ ∀ i s, readTest K i s ≤ readTest L i s := Iff.rfl

variable [BoundedOrder X]

theorem readTest_top (i : ι) (s : ℝ) :
    readTest (⊤ : Test ι X) i s = ⊤ := rfl

theorem readTest_finset_inf {α : Type*} (I : Finset α) (f : α → Test ι X) (i : ι) (s : ℝ) :
    readTest (I.inf f) i s = I.inf fun a => readTest (f a) i s := by
  classical
  induction I using Finset.induction with
  | empty => simp only [Finset.inf_empty, readTest_top]
  | insert a I ha ih => simp only [Finset.inf_insert, readTest_inf, ih]

def fixed {ι : Type*} (a : X) : Test ι X := fun _ => OrderHom.const _ a

omit [BoundedOrder X] in
theorem readTest_fixed (a : X) (i : ι) (s : ℝ) :
    readTest (fixed a) i s = a := rfl

variable [MetricSpace X] [LengthLattice X] [Fintype ι]

theorem dirInt {P Q : ℝ → X} (hP : Antitone P) (hQ : Antitone Q) (a b : ℝ) :
    IntervalIntegrable (fun s => dirDist (P s) (Q s)) volume a b :=
  (size_mono.comp_antitone hP).intervalIntegrable.sub
    (size_mono.comp_antitone (hP.inf hQ)).intervalIntegrable

theorem distInt {P Q : ℝ → X} (hP : Antitone P) (hQ : Antitone Q) (a b : ℝ) :
    IntervalIntegrable (fun s => dist (P s) (Q s)) volume a b := by
  simp only [dist_eq_dirDist_add]
  exact (dirInt hP hQ a b).add (dirInt hQ hP a b)

namespace Cut

variable (q : Cut)

theorem nonneg : 0 ≤ q.h := (abs_nonneg _).trans q.abs_le

theorem lo : -q.h ≤ q.h := neg_le_self q.nonneg

theorem weight_nonneg : 0 ≤ q.h - q.t := sub_nonneg.mpr ((le_abs_self _).trans q.abs_le)

theorem weight_le : q.h - q.t ≤ 2 * q.h := by linarith [(_root_.abs_le.mp q.abs_le).1]

/-- Directed distance integrated over detection thresholds and averaged
over sides. -/
def gap (K L : Test ι X) :=
  𝔼 i, ∫ s in -q.h..q.h, dirDist (readTest K i s) (readTest L i s)

def value (K : Test ι X) := cost q.h q.t (readTest K)

/-- The fee for restricting to U. -/
def fee (U : X) := (q.h - q.t) * dirDist ⊤ U

theorem value_eq (K : Test ι X) :
    q.value K = ⨅ U, q.fee U + q.gap (fixed U) K := rfl

open intervalIntegral

omit [Fintype ι] in
theorem intTest (K L : Test ι X) (i : ι) :
    IntervalIntegrable (fun s => dirDist (readTest K i s) (readTest L i s)) volume (-q.h) q.h :=
  dirInt (readTest_anti ..) (readTest_anti ..) _ _

theorem gap_nonneg (K L : Test ι X) : 0 ≤ q.gap K L :=
  Finset.expect_nonneg (fun _ _ => integral_nonneg q.lo (fun _ _ => dirDist_nonneg ..))

theorem gap_eq_zero {K L : Test ι X} (h : K ≤ L) : q.gap K L = 0 := by
  have h0 (i : ι) (s : ℝ) : dirDist (readTest K i s) (readTest L i s) = 0 :=
    dirDist_eq_zero.mpr (test_le.mp h i s)
  simp [gap, h0]

theorem pair_le_pair {Y : Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
    {K L K' L' : Test ι X} {M N M' N' : Test ι Y}
    (h : ∀ i s,
      dirDist (readTest K i s) (readTest L i s) + dirDist (readTest M i s) (readTest N i s) ≤
      dirDist (readTest K' i s) (readTest L' i s) + dirDist (readTest M' i s) (readTest N' i s)) :
    q.gap K L + q.gap M N ≤ q.gap K' L' + q.gap M' N' := by
  unfold gap
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect (fun i _ => ?_)
  rw [← integral_add (q.intTest K L i) (q.intTest M N i),
    ← integral_add (q.intTest K' L' i) (q.intTest M' N' i)]
  exact integral_mono q.lo ((q.intTest ..).add (q.intTest ..))
    ((q.intTest ..).add (q.intTest ..)) (h i)

private theorem gap_le_pair {K L K' L' M' N' : Test ι X}
    (h : ∀ i s, dirDist (readTest K i s) (readTest L i s) ≤
      dirDist (readTest K' i s) (readTest L' i s) + dirDist (readTest M' i s) (readTest N' i s)) :
    q.gap K L ≤ q.gap K' L' + q.gap M' N' := by
  refine (le_add_of_nonneg_right (q.gap_nonneg K K)).trans (q.pair_le_pair (fun i s => ?_))
  rw [dirDist_eq_zero.mpr le_rfl, add_zero]
  exact h i s

theorem gap_triangle (K L M : Test ι X) :
    q.gap K M ≤ q.gap K L + q.gap L M :=
  q.gap_le_pair (fun _ _ => dirDist_triangle ..)

theorem gap_inf (K L M N : Test ι X) :
    q.gap (K ⊓ M) (L ⊓ N) ≤ q.gap K L + q.gap M N := by
  refine q.gap_le_pair (fun i s => ?_)
  rw [readTest_inf, readTest_inf]
  exact (dirDist_triangle _ _ _).trans
    (add_le_add (dirDist_inf_right_le ..) (dirDist_inf_left_le ..))

theorem gap_inf_right (K L M : Test ι X) :
    q.gap (K ⊓ M) (L ⊓ M) ≤ q.gap K L :=
  (q.gap_inf ..).trans (by rw [q.gap_eq_zero le_rfl, add_zero])

theorem gap_finset_inf {α : Type*} (I : Finset α) (K L : α → Test ι X) :
    q.gap (I.inf K) (I.inf L) ≤ ∑ a ∈ I, q.gap (K a) (L a) := by
  classical
  induction I using Finset.induction with
  | empty => rw [Finset.inf_empty, Finset.inf_empty, q.gap_eq_zero le_rfl, Finset.sum_empty]
  | insert a I ha ih =>
    rw [Finset.inf_insert, Finset.inf_insert, Finset.sum_insert ha]
    exact (q.gap_inf ..).trans (add_le_add le_rfl ih)

theorem fee_def (U : X) : q.fee U = (q.h - q.t) * codim U := by
  rw [fee, dirDist_top_eq_codim]

theorem fee_top : q.fee (⊤ : X) = 0 := by rw [fee_def, codim_top, mul_zero]

theorem fee_nonneg (U : X) : 0 ≤ q.fee U :=
  mul_nonneg q.weight_nonneg (dirDist_nonneg ..)

theorem fee_anti : Antitone (q.fee : X → ℝ) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (dirDist_mono le_rfl h) q.weight_nonneg

theorem fee_modular (U V : X) :
    q.fee (U ⊓ V) + q.fee (U ⊔ V) = q.fee U + q.fee V := by
  simp only [fee_def, ← mul_add, codim_modular]

theorem value_le (K : Test ι X) (U : X) :
    q.value K ≤ q.fee U + q.gap (fixed U) K := by
  rw [value_eq]
  apply ciInf_le
  exact ⟨0, by rintro _ ⟨V,rfl⟩; exact add_nonneg (q.fee_nonneg V) (q.gap_nonneg ..)⟩

theorem le_value (K : Test ι X) {a : ℝ} (h : ∀ U, a ≤ q.fee U + q.gap (fixed U) K) :
    a ≤ q.value K := by
  rw [value_eq]
  exact le_ciInf h

theorem value_nonneg (K : Test ι X) : 0 ≤ q.value K :=
  q.le_value _ (fun U => add_nonneg (q.fee_nonneg U) (q.gap_nonneg ..))

theorem value_top : q.value (⊤ : Test ι X) = 0 :=
  le_antisymm ((q.value_le ⊤ ⊤).trans (by rw [q.gap_eq_zero le_top, q.fee_top, add_zero]))
    (q.value_nonneg _)

theorem value_compare (K L : Test ι X) : q.value K - q.value L ≤ q.gap L K := by
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine q.le_value _ (fun U => ?_)
  linarith only [q.value_le K U, q.gap_triangle (fixed U) L K]

theorem value_anti : Antitone (q.value : Test ι X → ℝ) := by
  intro K L h
  rw [← sub_nonpos]
  exact (q.value_compare ..).trans (q.gap_eq_zero h).le

theorem value_inf_compare (K L M : Test ι X) :
    q.value (K ⊓ M) - q.value (L ⊓ M) ≤ q.gap L K :=
  (q.value_compare ..).trans (q.gap_inf_right ..)

theorem value_equiv (e : X ≃o X) (he : ∀ x, size (e x) = size x)
    (K L : Test ι X) (h : ∀ i s, e (readTest K i s) = readTest L i s) :
    q.value K = q.value L := by
  rw [value_eq, value_eq]
  refine e.toEquiv.iInf_congr (fun U => ?_)
  change q.fee (e U) + q.gap (fixed (e U)) L = _
  simp only [fee_def, codim, he, gap, readTest_fixed, ← h, dirDist, ← map_inf]

end Cut

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport
