module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Toe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol


open Filter Topology BSD.Bound

section Family

variable {ι : Type*} {C : ι → Type*} [∀ i, Category (C i)] [∀ i, Preadditive (C i)]
  [∀ i, CostCat (C i)] [∀ i, Linear ℝ (C i)] [∀ i, CostLinear ℝ (C i)]
  {X Y : ∀ i, C i} {u w : ι → ℝ} {n : ι → ℕ} {F : ∀ i, Series (X i) (Y i)}

private lemma digit_weight (hf : EWeight u w F) (c r : ℂ)
    (a b : ∀ i, Fin (n i) × Bool) (m : ι → ℕ) :
    Weight u (fun i ↦ w i - m i) (fun i ↦ digit c r (a i) (b i) (m i) • F i (m i)) := by
  have hd (i : ι) : ‖digit c r (a i) (b i) (m i)‖ ≤ Real.exp (m i * (‖c‖ + ‖r‖)) := by
    rw [Real.exp_nat_mul]
    exact (digit_norm ..).trans (pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (‖c‖ + ‖r‖)]) _)
  refine ((hf.coeff (‖c‖ + ‖r‖ + 1) m).smul hd).of_le ?_
  intro i
  apply le_of_eq; ring

private lemma summable_digit (hf : EWeight u w F) (c r : ℂ)
    (a b : ∀ i, Fin (n i) × Bool) (i : ι) :
    Summable (fun m ↦ digit c r (a i) (b i) m • F i m) :=
  Weight.summable (Grading.nat u) (w := w)
    (F := fun j m ↦ digit c r (a j) (b j) m • F j m)
    ((digit_weight (hf.reindex (fun x : (_ : ι) × ℕ ↦ x.1)) c r (a <| ·.1) (b <| ·.1) Sigma.snd).mono
      (Grading.nat u).poly_base) i

/-- Weight of the remainder of an entry after a monomial cutoff. -/
lemma weight_bigCoeff_sub (hf : EWeight u w F) (c r : ℂ)
    (a b : ∀ i, Fin (n i) × Bool) (m : ι → ℕ) :
    Weight u (fun i ↦ w i - m i)
      (fun i ↦ bigCoeff (F i) c r (a i) (b i) -
        ∑ j ∈ Finset.range (m i), digit c r (a i) (b i) j • F i j) := by
  refine (Weight.tsum (Grading.nat u)
    (F := fun i j ↦ digit c r (a i) (b i) (j + m i) • F i (j + m i)) ?_).congr ?_
  · refine ((digit_weight (hf.reindex (fun x : (_ : ι) × ℕ ↦ x.1)) c r
      (a <| ·.1) (b <| ·.1) (fun x ↦ x.2 + m x.1)).mono (Grading.nat u).poly_base).of_le ?_
    intro x
    simp [Grading.decay, add_comm, sub_add_eq_sub_sub]
    exact le_of_eq (by ring)
  · intro i
    exact eq_sub_of_add_eq' ((summable_digit hf c r a b i).sum_add_tsum_nat_add (m i))

lemma weight_bigCoeff (hf : EWeight u w F) (c r : ℂ)
    (a b : ∀ i, Fin (n i) × Bool) :
    Weight u w (fun i ↦ bigCoeff (F i) c r (a i) (b i)) := by
  simpa using weight_bigCoeff_sub hf c r a b (fun _ ↦ 0)

end Family

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {X Y Z : C}

open Finset in
private lemma cauchy {a : ℕ → (X ⟶ Y)} {b : ℕ → (Y ⟶ Z)} {A : X ⟶ Y} {B : Y ⟶ Z}
    (ha : HasSum a A) (hb : HasSum b B)
    (hs : Summable (fun p : ℕ × ℕ ↦ a p.1 ≫ b p.2)) :
    HasSum (fun n ↦ ∑ p ∈ antidiagonal n, a p.1 ≫ b p.2) (A ≫ B) := by
  have h₁ (i : ℕ) : HasSum (fun j ↦ a i ≫ b j) (a i ≫ B) := by
    simp_rw [HasSum, ← Preadditive.comp_sum]
    exact tendsto_cost_comp tendsto_const_nhds hb
  have h₂ : HasSum (fun i ↦ a i ≫ B) (A ≫ B) := by
    simp_rw [HasSum, ← Preadditive.sum_comp]
    exact tendsto_cost_comp ha tendsto_const_nhds
  rw [← (hs.hasSum.prod_fiberwise h₁).unique h₂]
  apply (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hs.hasSum).sigma
  intro n
  rw [← Finset.sum_finset_coe]
  exact hasSum_fintype _

variable [Linear ℝ C] [CostLinear ℝ C] {n : ℕ} {f : Series X Y}

/-- Series formula for a real matrix entry of the jet. -/
lemma hasSum_bigCoeff (hf : IsEntire f) (c r : ℂ) (i j : Fin n × Bool) :
    HasSum (fun m ↦ digit c r i j m • f m) (bigCoeff f c r i j) :=
  (summable_digit (hf.eWeight (fun _ ↦ 0)) c r (fun _ ↦ i) (fun _ ↦ j) ()).hasSum

lemma bigCoeff_add {g : Series X Y} (hf : IsEntire f) (hg : IsEntire g)
    (c r : ℂ) (i j : Fin n × Bool) :
    bigCoeff (f + g) c r i j = bigCoeff f c r i j + bigCoeff g c r i j := by
  apply (hasSum_bigCoeff (hf.add hg) c r i j).unique
  simp_rw [Formal.add_apply, smul_add]
  exact (hasSum_bigCoeff hf ..).add (hasSum_bigCoeff hg ..)

lemma bigCoeff_smul (hf : IsEntire f) (x : ℝ) (c r : ℂ) (i j : Fin n × Bool) :
    bigCoeff (x • f) c r i j = x • bigCoeff f c r i j := by
  apply (hasSum_bigCoeff (hf.smul x) c r i j).unique
  simp_rw [Formal.smul_apply, smul_comm _ x]
  exact (hasSum_bigCoeff hf ..).const_smul _

variable {g : Series Y Z}

private lemma summable_pair (hf : IsEntire f) (hg : IsEntire g)
    (c r : ℂ) (i j k : Fin n × Bool) :
    Summable (fun p : ℕ × ℕ ↦
      (digit c r k j p.1 • f p.1) ≫ (digit c r i k p.2 • g p.2)) := by
  let S := (_ : Unit) × (ℕ × ℕ)
  let G := Grading.nat (fun _ : Unit ↦ 0)
  refine Weight.summable (G.prod G) (C := fun _ ↦ C) (X := fun _ ↦ X) (Y := fun _ ↦ Z)
    (w := fun _ ↦ 0)
    (F := fun _ (p : ℕ × ℕ) ↦ (digit c r k j p.1 • f p.1) ≫ (digit c r i k p.2 • g p.2)) ?_ ()
  refine ((digit_weight (hf.eWeight (G.prod G).param) c r (fun _ ↦ k) (fun _ ↦ j)
    (fun s : S ↦ s.2.1)).comp (digit_weight (hg.eWeight (G.prod G).param) c r (fun _ ↦ i)
      (fun _ ↦ k) (fun s : S ↦ s.2.2))).of_le ?_
  intro s
  change (0:ℝ) - s.2.1 + (0 - s.2.2) ≤ 0 - ↑(s.2.1 + s.2.2 : ℕ)
  rw [Nat.cast_add]
  exact le_of_eq (by ring)

open Finset in
lemma bigCoeff_comp (hf : IsEntire f) (hg : IsEntire g)
    (c r : ℂ) (i j : Fin n × Bool) :
    bigCoeff (f ≫ g) c r i j = ∑ k, bigCoeff f c r k j ≫ bigCoeff g c r i k := by
  have hh (k : Fin n × Bool) := cauchy (hasSum_bigCoeff hf ..) (hasSum_bigCoeff hg ..)
    (summable_pair hf hg c r i j k)
  apply (hasSum_bigCoeff (hf.comp hg) c r i j).unique
  refine (hasSum_sum fun k _ ↦ hh k).congr_fun fun m ↦ ?_
  rw [Formal.comp_apply, smul_sum, sum_comm (s := univ)]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← mem_antidiagonal.mp hp, digit_add, sum_smul]
  exact sum_congr rfl fun _ _ ↦ by rw [mul_smul, Linear.smul_comp, Linear.comp_smul]

variable {W : C} {u v : Series W W}

lemma hasSum_bigJet (hu : IsEntire u) (c r : ℂ) (i j : Fin n × Bool) :
    HasSum (fun m ↦ digit c r i j m • (show End W from u m)) (bigJet u c r n i j) :=
  hasSum_bigCoeff hu ..

lemma bigJet_add (hu : IsEntire u) (hv : IsEntire v) (c r : ℂ) (n : ℕ) :
    bigJet (u + v) c r n = bigJet u c r n + bigJet v c r n :=
  Matrix.ext fun _ _ ↦ bigCoeff_add hu hv ..

lemma bigJet_smul (hu : IsEntire u) (x : ℝ) (c r : ℂ) (n : ℕ) :
    bigJet (x • u) c r n = x • bigJet u c r n :=
  Matrix.ext fun _ _ ↦ bigCoeff_smul hu ..

lemma bigJet_comp (hu : IsEntire u) (hv : IsEntire v) (c r : ℂ) (n : ℕ) :
    bigJet (u ≫ v) c r n = bigJet v c r n * bigJet u c r n :=
  Matrix.ext fun _ _ ↦ bigCoeff_comp hu hv ..

lemma bigJet_mem (hu : IsEntire u) (S : Submodule ℝ (End W)) (hc : IsClosed (S : Set (End W)))
    (h : ∀ m, (show End W from u m) ∈ S)
    (c r : ℂ) (i j : Fin n × Bool) :
    bigJet u c r n i j ∈ S :=
  hc.mem_of_tendsto (hasSum_bigJet hu c r i j)
    (Eventually.of_forall fun _ ↦ S.sum_mem fun m _ ↦ S.smul_mem _ (h m))

end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
