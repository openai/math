module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Single
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Exposure manipulations
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet

open Classical Set

variable {ι κ κ' : Type} (S : Sheet ι κ)

lemma len_nonneg (i : κ) : 0 ≤ S.len i := le_max_right _ _

lemma span_le (i : κ) : S.hi i - S.lo i ≤ S.len i := le_max_left _ _

@[simp] lemma len_translate (x : κ → ℝ) : (S.translate x).len = S.len := by
  funext i
  simp [translate, len]

@[simp] lemma translate_zero : S.translate 0 = S := by simp [translate]

lemma translate_add (x y : κ → ℝ) :
    S.translate (x + y) = (S.translate x).translate y := by simp [translate, add_assoc]

def oneAt (i : κ) : Sheet ι Unit := single (S.color i) (S.lo i) (S.hi i)

/-- Keep only some exposures, replacing other lengths with zero. -/
def part (s : Finset κ) : Sheet ι κ :=
  ⟨S.color, (fun i => if i ∈ s then S.lo i else S.hi i), S.hi⟩

lemma len_part (s : Finset κ) (i : κ) :
    (S.part s).len i = if i ∈ s then S.len i else 0 := by
  by_cases h : i ∈ s <;> simp [len, part, h]

variable {Z : Sheet ι κ} {δ : ℝ}

lemma Near.refl (h : 0 ≤ δ) : S.Near S δ := by simp [Near, h]

variable {S} in
lemma Near.symm (h : S.Near Z δ) : Z.Near S δ :=
  ⟨h.1.symm, fun i => (abs_sub_comm ..).trans_le (h.2.1 i),
    fun i => (abs_sub_comm ..).trans_le (h.2.2 i)⟩

variable {S} in
lemma Near.mono (h : S.Near Z δ) {d : ℝ} (hle : δ ≤ d) : S.Near Z d :=
  ⟨h.1, fun i => (h.2.1 i).trans hle, fun i => (h.2.2 i).trans hle⟩

variable {S} in
lemma Near.len (h : S.Near Z δ) (i : κ) :
    S.len i ≤ Z.len i + 2 * δ := by
  have hδ := (abs_nonneg _).trans (h.2.1 i)
  refine max_le ?_ (by linarith [Z.len_nonneg i])
  linarith [(abs_le.mp (h.2.1 i)).1, (abs_le.mp (h.2.2 i)).2, Z.span_le i]

/-- Pairwise intersection of bands; keep the left color. -/
def meet (S Z : Sheet ι κ) : Sheet ι κ :=
  ⟨S.color, S.lo ⊔ Z.lo, S.hi ⊓ Z.hi⟩

variable {S} in
lemma Near.meet_comm (h : S.Near Z δ) : S.meet Z = Z.meet S := by
  rw [meet, meet, h.1, sup_comm, inf_comm]

variable {S} in
lemma Near.to_meet (h : S.Near Z δ) : S.Near (S.meet Z) δ := by
  refine ⟨rfl, fun i => ?_, fun i => ?_⟩
  · have hh := h.2.1 i
    change |S.lo i - max _ _| ≤ δ
    rcases max_choice (S.lo i) (Z.lo i) with e|e
    · simpa [e] using (abs_nonneg _).trans hh
    · rwa [e]
  · have hh := h.2.2 i
    change |S.hi i - min _ _| ≤ δ
    rcases min_choice (S.hi i) (Z.hi i) with e|e
    · simpa [e] using (abs_nonneg _).trans hh
    · rwa [e]

variable [Fintype κ] [Fintype κ']

lemma total_nonneg : 0 ≤ S.total :=
  Finset.sum_nonneg fun i _ => S.len_nonneg i

lemma mass_nonneg (j : ι) : 0 ≤ S.mass j :=
  Finset.sum_nonneg fun i _ => by split; exact S.len_nonneg i; exact le_rfl

lemma mass_le (j : ι) : S.mass j ≤ S.total :=
  Finset.sum_le_sum fun i _ => by split; exact le_rfl; exact S.len_nonneg i

lemma sum_mass [Fintype ι] : ∑ i, S.mass i = S.total := by
  simp only [mass, total]
  rw [Finset.sum_comm]
  simp

@[simp] lemma total_translate (x : κ → ℝ) : (S.translate x).total = S.total := by
  simp [total]

@[simp] lemma mass_translate (x : κ → ℝ) : (S.translate x).mass = S.mass := by
  funext i
  simp only [mass, len_translate]; rfl

variable {S} in
lemma Near.total (h : S.Near Z δ) :
    S.total ≤ Z.total + Fintype.card κ * (2 * δ) := by
  simpa only [Sheet.total, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.len i)

lemma count_meet_le (Z : Sheet ι κ) : (S.meet Z).count ≤ S.count := by
  intro u j
  apply Finset.sum_le_sum
  intro i _
  split
  · next h =>
      rw [ite_eq_left ⟨h.1, Ioc_subset_Ioc (le_max_left ..) (min_le_left ..) h.2⟩]
  · exact Nat.zero_le _

lemma count_sum : S.count = ∑ i, (S.oneAt i).count := by
  funext u j
  simp only [Finset.sum_apply, oneAt, count_single]
  exact Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl

lemma oneAt_le (i : κ) : (S.oneAt i).count ≤ S.count := by
  rw [S.count_sum]
  exact Finset.single_le_sum (f := fun i => (S.oneAt i).count)
    (fun _ _ _ _ => Nat.zero_le _) (Finset.mem_univ _)

lemma part_univ : S.part Finset.univ = S := by simp [part]

lemma total_part (s : Finset κ) : (S.part s).total = ∑ i ∈ s, S.len i := by
  simp [total, len_part]

lemma count_part (s : Finset κ) : (S.part s).count = ∑ i ∈ s, (S.oneAt i).count := by
  rw [count_sum]
  refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm.trans ?_
  · intro i _ hi
    funext u j
    simp [oneAt, count_single, part, hi]
  · exact Finset.sum_congr rfl fun i hi => by simp [oneAt, part, hi]

lemma count_part_le (s : Finset κ) : (S.part s).count ≤ S.count := by
  rw [count_part, S.count_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma count_insert [DecidableEq κ] {s : Finset κ} {i : κ} (h : i ∉ s) :
    (S.part (insert i s)).count = (S.oneAt i).count + (S.part s).count := by
  rw [count_part, count_part, Finset.sum_insert h]

/-- No multiplicity (per-coordinate disjointness). -/
def Plain : Prop := ∀ u j, S.count u j ≤ 1

lemma Plain.mono {S : Sheet ι κ} {Z : Sheet ι κ'} (h : S.Plain) (le : Z.count ≤ S.count) :
    Z.Plain := fun u j => (le u j).trans (h u j)

variable {S} in
lemma Plain.unique (h : S.Plain) {u : ℝ} {i k : κ}
    (hi : u ∈ S.band i) (hk : u ∈ S.band k) (e : S.color i = S.color k) : i = k := by
  by_contra ne
  have le : (S.part {i,k}).Plain := h.mono (S.count_part_le _)
  specialize le u (S.color k)
  rw [count_part, Finset.sum_pair ne] at le
  change (S.oneAt i).count u _ + (S.oneAt k).count u _ ≤ _ at le
  rw [oneAt, oneAt, count_single, count_single, ite_eq_left ⟨e,hi⟩, ite_eq_left ⟨rfl,hk⟩] at le
  contradiction

lemma count_empty {S : Sheet ι κ} (h : ∀ i, S.hi i ≤ S.lo i) : S.count = 0 := by
  funext u j
  simp [count, band, Ioc_eq_empty_of_le (h _)]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet

end
end

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet

open MeasureTheory Classical Set

variable {ι κ κ' : Type} [Fintype κ] [Fintype κ'] (S : Sheet ι κ) (j : ι)

omit [Fintype κ] in
private lemma one_integral (i : κ) :
    Integrable (fun u => ((S.oneAt i).count u j : ℝ)) ∧
    (∫ u, ((S.oneAt i).count u j : ℝ)) = if S.color i = j then S.len i else 0 := by
  by_cases e : S.color i = j
  · rw [show (fun u => ((S.oneAt i).count u j : ℝ)) = (S.band i).indicator (fun _ => (1 : ℝ)) from ?_]
    · refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (by simp)), ?_⟩
      simp [band, integral_indicator measurableSet_Ioc, e, len]
    · funext u; simp [oneAt, count_single, e, band, Set.indicator]
  · simp [oneAt, count_single, e]

private lemma count_integral :
    Integrable (fun u => (S.count u j : ℝ)) ∧ (∫ u, (S.count u j : ℝ)) = S.mass j := by
  rw [S.count_sum]
  simp only [Finset.sum_apply, Nat.cast_sum]
  have h : ∀ i ∈ Finset.univ, Integrable (fun u => ((S.oneAt i).count u j : ℝ)) :=
    fun i _ => (S.one_integral j i).1
  rw [integral_finsetSum _ h]
  exact ⟨integrable_finsetSum _ h, Finset.sum_congr rfl fun i _ => (S.one_integral j i).2⟩

public section

variable {S j} {Z : Sheet ι κ'}

lemma mass_mono (h : S.count ≤ Z.count) : S.mass ≤ Z.mass := by
  intro j
  rw [← (S.count_integral j).2, ← (Z.count_integral j).2]
  exact integral_mono (S.count_integral j).1 (Z.count_integral j).1 fun u =>
    Nat.cast_le.mpr (h u j)

lemma total_mono [Fintype ι] (h : S.count ≤ Z.count) : S.total ≤ Z.total := by
  rw [← sum_mass, ← sum_mass]
  exact Finset.sum_le_sum fun j _ => mass_mono h j

lemma total_eq [Fintype ι] (h : S.count = Z.count) : S.total = Z.total :=
  le_antisymm (total_mono h.le) (total_mono h.ge)

variable {u : Type} [Fintype u] {T : Sheet ι u}

lemma mass_add (h : S.count = Z.count + T.count) (j : ι) :
    S.mass j = Z.mass j + T.mass j := by
  rw [← (S.count_integral j).2, ← (Z.count_integral j).2, ← (T.count_integral j).2,
    ← integral_add (Z.count_integral j).1 (T.count_integral j).1, h]
  simp only [Pi.add_apply, Nat.cast_add]

lemma total_add [Fintype ι] (h : S.count = Z.count + T.count) :
    S.total = Z.total + T.total := by
  rw [← sum_mass, ← sum_mass, ← sum_mass, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => mass_add h j

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet

end

/-!
# Subdivision into short pieces
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet

open Classical Real Set

variable {ι κ κ' : Type}

def empty : Sheet ι Empty := ⟨Empty.elim, Empty.elim, Empty.elim⟩

def append (S : Sheet ι κ) (T : Sheet ι κ') : Sheet ι (κ ⊕ κ') :=
  ⟨Sum.elim S.color T.color, Sum.elim S.lo T.lo, Sum.elim S.hi T.hi⟩

lemma count_append [Fintype κ] [Fintype κ'] (S : Sheet ι κ) (T : Sheet ι κ') :
    (S.append T).count = S.count + T.count := by
  funext u j
  rw [count, Fintype.sum_sum_type]
  rfl

variable {κs : κ → Type}

def collect (S : (i : κ) → Sheet ι (κs i)) : Sheet ι (Σ i, κs i) :=
  ⟨fun j => (S j.1).color j.2, fun j => (S j.1).lo j.2, fun j => (S j.1).hi j.2⟩

lemma count_collect [Fintype κ] [∀ i, Fintype (κs i)]
    (S : (i : κ) → Sheet ι (κs i)) :
    (collect S).count = ∑ i, (S i).count := by
  funext u j
  simp only [count, Fintype.sum_sigma, Finset.sum_apply]
  rfl

/-- Width positive and ≤1/2. -/
def Short (a z : ℝ) := a < z ∧ z - a ≤ 1/2

lemma split_single (j : ι) {a b z : ℝ} (hab : a ≤ b) (hbz : b ≤ z) :
    (single j a z).count = (single j a b).count + (single j b z).count := by
  funext u k
  simp only [Pi.add_apply, count_single, ← Ioc_union_Ioc_eq_Ioc hab hbz, mem_union]
  have : ¬(u ∈ Ioc a b ∧ u ∈ Ioc b z) := fun ⟨h,t⟩ => h.2.not_gt t.1
  split_ifs <;> first | rfl | tauto

/-- Weight tracking endpoint errors. -/
def edge (B z : ℝ) := (1 + B - z) * exp z

lemma edge_pos {B z : ℝ} (h : z ≤ B) : 0 < edge B z :=
  mul_pos (by linarith) (exp_pos _)

lemma edge_le (B z : ℝ) : edge B z ≤ exp B := by
  rw [edge, ← le_div_iff₀ (exp_pos _), ← exp_sub]
  linarith [Real.add_one_le_exp (B - z)]

private def pot (B z : ℝ) := 3 * (edge B z + exp z)

private lemma step {B z : ℝ} (h : z ≤ B) :
    pot B (z - 1/2) + edge B z ≤ pot B z := by
  have le : 3 * exp (z - 1/2) ≤ 2 * exp z := by
    rw [exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
    nlinarith [add_one_le_exp (1/2), exp_pos z]
  unfold pot edge
  linarith [mul_le_mul_of_nonneg_left le (by linarith : 0 ≤ 1 + B - (z - 1/2) + 1)]

private lemma cut_one (j : ι) (a z : ℝ) :
    ∃ (k : Type) (_ : Fintype k) (T : Sheet ι k),
      (single j a z).count = T.count ∧
      (∀ i, Short (T.lo i) (T.hi i)) ∧
      (∀ i, T.hi i ≤ z) ∧
      ∀ B, z ≤ B → ∑ i, edge B (T.hi i) ≤ pot B z := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * (z - a))
  induction n generalizing z with
  | zero =>
    refine ⟨Empty, inferInstance, empty, ?_, fun i => i.elim, fun i => i.elim, ?_⟩
    · have : z ≤ a := by push_cast at hn; linarith
      exact (count_empty (S := single j a z) (fun _ => this)).trans
        (count_empty (S := empty) (fun i => i.elim)).symm
    · intro B h
      rw [Fintype.sum_empty, pot]
      linarith [edge_pos h, exp_pos z]
  | succ n ih =>
    by_cases tiny : 2 * (z - a) ≤ n
    · exact ih _ tiny
    have lt : a < z := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
    by_cases short : z - a ≤ 1/2
    · exact ⟨Unit, inferInstance, single j a z, rfl, fun _ => ⟨lt,short⟩,
        fun _ => le_rfl, fun B h => by
          simp only [single, Fintype.sum_unique, pot]
          linarith [edge_pos h, exp_pos z]⟩
    obtain ⟨k,inst,T,e,q,r,c⟩ := ih (z - 1/2) (by push_cast at hn; linarith)
    refine ⟨k ⊕ Unit, inferInstance, T.append (single j (z - 1/2) z), ?_, ?_, ?_, ?_⟩
    · rw [count_append, ← e, ← split_single _ (by linarith) (by linarith)]
    · rintro (i|i)
      · exact q i
      · change Short (z - 1/2) z
        constructor <;> linarith
    · rintro (i|i)
      · exact (r i).trans (by linarith)
      · exact le_rfl
    · intro B h
      simp only [append, single, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
      exact (add_le_add_left (c B (by linarith)) _).trans (step h)

/-- Short subdivision with geometric endpoint bound. -/
lemma subdivide [Fintype κ] (S : Sheet ι κ) :
    ∃ (k : Type) (_ : Fintype k) (T : Sheet ι k),
      S.count = T.count ∧
      (∀ i, Short (T.lo i) (T.hi i)) ∧
      ∀ B, (∀ i, S.hi i ≤ B) →
        (∀ i, T.hi i ≤ B) ∧
        ∑ i, edge B (T.hi i) ≤ Fintype.card κ * (6 * exp B) := by
  choose k inst T e q r c using fun i => cut_one (S.color i) (S.lo i) (S.hi i)
  refine ⟨Σ i, k i, inferInstance, collect T, ?_, fun i => q i.1 i.2, fun B h =>
    ⟨fun i => (r i.1 i.2).trans (h i.1), ?_⟩⟩
  · rw [count_collect, S.count_sum]
    exact Finset.sum_congr rfl fun i _ => e i
  · rw [Fintype.sum_sigma]
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    apply Finset.sum_le_card_nsmul
    intro i _
    apply (c i B (h i)).trans
    unfold pot; linarith [edge_le B (S.hi i), exp_le_exp.mpr (h i)]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet
