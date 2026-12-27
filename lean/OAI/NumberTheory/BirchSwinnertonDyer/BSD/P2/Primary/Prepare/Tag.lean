module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Agenda

/-!
# Price bounds

For a tuple X at cost comparison, use the sticker union of its
stamps, with a spark for the fixed agenda level. Sticker degree
therefore grows polynomially in the low-point root order. This is
the key distinction between sticker prices for costs and prices
for local comparisons, where we use more generous bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology

variable {ι : Type} [Fintype ι]

abbrev Tuple (p : Problem ι) := ∀ i, (p.P i).Point

def value (p : Problem ι) (i : ι) (x : (p.P i).Point) := p.a i * (p.P i).ht x

def total (p : Problem ι) (X : Tuple p) := p.W + ∑ i, value p i (X i)

namespace Agenda
variable {p : Problem ι} (A : Agenda p)

def rate (u : ℝ) (X : Tuple p) (i : ι) := Adapt.rate (X i) (p.a i) (A.C i) u

def tag (X : Tuple p) : Sticker :=
  insert A.L.spark (univ.biUnion fun i ↦ (p.P i).stamp (X i))

end Agenda

omit [Fintype ι] in
lemma aper (p : Problem ι) (i : ι) : (0:ℝ) < p.a i := by exact_mod_cast p.a_pos i

omit [Fintype ι] in
lemma value_nn (p : Problem ι) (i x) : 0 ≤ value p i x :=
  mul_nonneg (aper p i).le ((p.P i).ht_nonneg' x)

variable (p : Problem ι)

lemma W_le_total (X) : p.W ≤ total p X :=
  le_add_of_nonneg_right (sum_nonneg fun i _ ↦ value_nn p i (X i))

lemma total_pos (X) : 0 < total p X := p.W_pos.trans_le (W_le_total ..)

lemma total_le {X Y : Tuple p} (i) (e : ∀ j, j ≠ i → X j = Y j) :
    total p X ≤ total p Y + value p i (X i) := by
  simp only [total, ← add_sum_erase _ _ (mem_univ i)]
  have eq : ∑ j ∈ univ.erase i, value p j (X j) = ∑ j ∈ univ.erase i, value p j (Y j) :=
    sum_congr rfl fun j hj ↦ by rw [e j (mem_erase.mp hj).1]
  rw [eq]
  linarith only [value_nn p i (Y i)]

private def kappa (i : ι) := p.W⁻¹ + (p.a i : ℝ)⁻¹

omit [Fintype ι] in
private lemma kappa_nn (i : ι) : 0 ≤ kappa p i :=
  add_nonneg (inv_nonneg.mpr p.W_pos.le) (inv_nonneg.mpr (aper p i).le)

private lemma ht_bound (X) (i) : 1 + (p.P i).ht (X i) ≤ kappa p i * total p X := by
  rw [kappa,add_mul]
  refine add_le_add ((le_inv_mul_iff₀ p.W_pos).mpr (by rw [mul_one]; exact W_le_total ..))
    ((le_inv_mul_iff₀ (aper p i)).mpr ?_)
  exact (single_le_sum (fun j _ ↦ value_nn p j (X j)) (mem_univ i)).trans
    (le_add_of_nonneg_left p.W_pos.le)

lemma price_nn (t : Sticker) (k : ℕ) : 0 ≤ t.price k := by
  unfold Sticker.price
  have := sum_nonneg (s := t) fun x _ ↦ hgt_nonneg x
  positivity

namespace Agenda
variable {p} (A : Agenda p)

lemma rate_nn {u : ℝ} (hu : 0 ≤ u) (X) : 0 ≤ A.rate u X :=
  fun i ↦ Adapt.rate_nonneg (p.a_pos i).le (A.cpos i).le hu

lemma rate_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, 0 ≤ u → ∀ X,
    p.W + ∑ i, A.rate u X i ≤ (1+u*C)*total p X := by
  refine ⟨∑ i, A.C i * kappa p i,
    sum_nonneg fun i _ ↦ mul_nonneg (A.cpos i).le (kappa_nn ..), fun u hu X ↦ ?_⟩
  rw [add_mul,one_mul,mul_sum,sum_mul,total,add_assoc, ← sum_add_distrib]
  apply add_le_add le_rfl
  refine sum_le_sum fun i _ ↦ ?_
  unfold rate Adapt.rate
  rw [← mul_assoc u, mul_assoc (u * A.C i)]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (ht_bound p X i) (mul_nonneg hu (A.cpos i).le))

lemma spark_mem (X) : A.L.spark ∈ A.tag X := mem_insert_self ..

lemma stamp_le (X) (i) : (p.P i).stamp (X i) ⊆ A.tag X :=
  fun _ hx ↦ mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ i,hx⟩)

lemma valid (X) {F} (hf : A.L ≤ F) (b : ∀ i, (p.P i).Based (X i) F) :
    (A.tag X).Valid F := by
  refine ⟨fun x hx ↦ ?_,A.L,A.L.spark_le
    (IntermediateField.subset_adjoin ℚ _ (A.spark_mem X))⟩
  rcases mem_insert.mp hx with rfl|hx
  · exact Level.le_iff.mp hf A.L.spark_mem
  obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
  exact ((p.P i).stamped _).mp (b i) x hx

lemma tag_card (X) : (A.tag X).card ≤ (∑ i, ((p.P i).deg + 2)) + 1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right (card_biUnion_le.trans
    (sum_le_sum fun i _ ↦ (p.P i).stamp_card _)) _)

lemma tag_degree (X) {M : ℕ} (h : ∀ i, ((p.P i).stamp (X i)).degree ≤ M) :
    (A.tag X).degree ≤ M ^ Fintype.card ι * Sticker.degree {A.L.spark} := by
  rw [tag, ← card_univ]
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [biUnion_insert, ← union_insert,card_insert_of_notMem hi,pow_succ',mul_assoc]
      exact (Sticker.degree_union ..).trans (Nat.mul_le_mul (h i) ih)

lemma tag_height : ∃ C : ℝ, 0 ≤ C ∧ ∀ X, 1 + ∑ z ∈ A.tag X, hgt z ≤ C * total p X := by
  have cost i : 0 ≤ (p.P i).inkCost * kappa p i :=
    mul_nonneg (p.P i).inkCost_pos.le (kappa_nn ..)
  let spark := hgt A.L.spark / p.W
  have sp : 0 ≤ spark := div_nonneg (hgt_nonneg _) p.W_pos.le
  let K := spark + ∑ i, (p.P i).inkCost * kappa p i
  have le : spark ≤ K := le_add_of_nonneg_right (sum_nonneg fun i _ ↦ cost i)
  have nn := sp.trans le
  have w := p.W_pos
  refine ⟨p.W⁻¹ + (((∑ i, ((p.P i).deg + 2)) + 1 : ℕ) : ℝ) * K, by positivity, fun X ↦ ?_⟩
  rw [add_mul,mul_assoc]
  refine add_le_add ((le_inv_mul_iff₀ w).mpr (by rw [mul_one]; exact W_le_total ..)) ?_
  have t := (total_pos p X).le
  refine (sum_le_card_nsmul _ _ (K * total p X) (fun z hz ↦ ?_)).trans ?_
  swap
  · rw [nsmul_eq_mul]
    gcongr
    exact A.tag_card X
  rcases mem_insert.mp hz with rfl | hz
  · have eq : spark * p.W = hgt A.L.spark := div_mul_cancel₀ _ w.ne'
    exact eq.ge.trans (mul_le_mul le (W_le_total ..) w.le nn)
  obtain ⟨i,_,hz⟩ := mem_biUnion.mp hz
  have le' : (p.P i).inkCost * kappa p i ≤ K :=
    (single_le_sum (fun j _ ↦ cost j) (mem_univ i)).trans (le_add_of_nonneg_left sp)
  refine le_trans ((p.P i).stamp_height _ hz)
    (le_trans ?_ (mul_le_mul_of_nonneg_right le' t))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht_bound p X i) (p.P i).inkCost_pos.le

lemma price_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ∀ M : ℕ, 0 < M →
    (∀ i, ((p.P i).stamp (X i)).degree ≤ M) →
    (A.tag X).price A.k ≤ (C * (M : ℝ)^priceExp ι A.k) * total p X := by
  obtain ⟨C,nn,h⟩ := A.tag_height
  let K := 2 + Sticker.degree {A.L.spark} + ((∑ i, ((p.P i).deg + 2)) + 1)
  refine ⟨(K:ℝ)^A.k * C,by positivity,fun X M pos deg ↦ ?_⟩
  have b : 2 + (A.tag X).degree + (A.tag X).card ≤ M ^ Fintype.card ι * K := by
    unfold K
    have mp := Nat.one_le_pow (Fintype.card ι) M pos
    rw [Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ mp) (A.tag_degree X deg))
      ((A.tag_card X).trans (Nat.le_mul_of_pos_left _ mp))
  calc
    _ ≤ ((M:ℝ)^Fintype.card ι * K)^A.k * (C * total p X) := by
        have nonneg := sum_nonneg (s := A.tag X) fun z _ ↦ hgt_nonneg z
        unfold Sticker.price
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast b) _)
          (h X) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,priceExp,pow_mul]; ring

end Agenda

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
