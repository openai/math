module

public import OAI.NumberTheory.Langlands.Bose.Roots
public import OAI.NumberTheory.Langlands.Bose.Ports
import OAI.NumberTheory.Langlands.Tensor.Sheet.Product
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-! # Taps at coefficient readout -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

open MvPolynomial
namespace Roots

variable {E K ι : Type} [Field K] [Fintype ι] {A : Type} [CommRing A] [Algebra K A]


def mon (z : ι → A) (n : ι → ℕ) := ∏ i, z i ^ n i

def taps (R : Roots E ι) (b : ℝ) (z : ι → A) : Sheet E A :=
  ∏ i, tap b (R.o i) (z i)

variable (R : Roots E ι)

def sites (i : ι) := (R.o i).1

def fee (b : ℝ) (i : ι) (n : ℕ) := -(n*((R.o i).2/b))

def bothFee (b : ℝ) (i : ι) (j : ℕ × ℕ) := R.fee b i j.1 + j.2*((R.o i).2/b)

variable (b : ℝ) (s : Back E K A) (x : Sheet E (MvPolynomial ι A))

theorem alone (θ : MvPolynomial ι A → MvPolynomial ι A) :
    (R.extend b s).applyTo (x.map θ) =
    (Sheet.mk (ports R.sites (R.fee b)) id).zipWith (x.zip s)
      (fun n fg => fg.2 (extract R.q n (θ fg.1))) := by
  rw [apply, Back.applyTo, Sheet.zipWith_comm, lower, Sheet.zipWith_map_right, Sheet.zipWith_assoc]
  rfl

theorem both (z : ι → MvPolynomial ι A) :
    (R.extend b s).applyTo (R.taps b z * x) =
    (Sheet.mk (ports R.sites (R.bothFee b)) id).zipWith (x.zip s)
      (fun j fg => fg.2 (extract R.q (fun i => (j i).1) (mon z (fun i => (j i).2) * fg.1))) := by
  let u := Sheet.mk (ports R.sites (R.fee b)) id
  rw [apply, Back.applyTo, Sheet.zipWith_comm, lower]
  have assoc :
      u.zipWith (R.taps b z * x) (fun n f => extract R.q n f) =
      (u.zip (R.taps b z)).zipWith x (fun na f => extract R.q na.1 (na.2 * f)) :=
    by symm; exact Sheet.zipWith_assoc_of _ _ _ (fun _ _ _ => rfl)
  have pack :
      u.zip (R.taps b z) =
      (Sheet.mk (ports R.sites (R.bothFee b)) id).map
        (fun j => ((fun i => (j i).1), mon z (fun i => (j i).2))) := by
    have : R.taps b z =
        Sheet.mk (ports R.sites (fun i (n : ℕ) => n*((R.o i).2/b))) (mon z) :=
      Sheet.prod_mk ..
    rw [this, Sheet.zip_mk, ports_merge, Sheet.map_mk]
    rfl
  rw [show R.fmt b = ports R.sites (R.fee b) by rfl, assoc, pack, Sheet.zipWith_assoc, Sheet.zipWith_map_left]


theorem monomial_fin (m : ι → ℕ) (a : A) : monomial (fin m) a = C a * mon X m := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [mon]

theorem mon_X (m : ι → ℕ) : mon X m = monomial (fin m) (1 : A) := by simp [monomial_fin]

open Classical in
theorem extract_mon (q) (m k : ι → ℕ) (f : MvPolynomial ι A) :
    extract q m (mon X k * f) =
      if allowed q m ∧ k ≤ m then extract q (m-k) f else 0 := by
  have h : fin k ≤ fin m ↔ k ≤ m := by
    change (∀ i, fin k i ≤ fin m i) ↔ _
    simp only [fin_apply]; rfl
  have d : fin m - fin k = fin (m-k) := by ext; simp
  rw [mon_X, extract_apply, coeff_monomial_mul', one_mul, d, extract_apply]
  by_cases hm : allowed q m
  · have : allowed q (m-k) := fun hq i => (Nat.sub_le ..).trans_lt (hm hq i)
    simp [hm, this, h]
  · simp [hm]


variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem root_le (σ : Stage E K) :
    bill σ.p (R.extend σ.b s) (R.taps σ.b X * x) ≤
      bill σ.p (R.extend σ.b s) x := by
  classical
  have alone' := R.alone σ.b s x id
  rw [Sheet.map_id] at alone'
  rw [bill, bill, both, alone']
  let M (_ : ι) (j : ℕ × ℕ) (n : ℕ) : K :=
    if ((R.q ≠ 0 → j.1 < R.q) ∧ j.2 ≤ j.1) ∧ n = j.1-j.2 then 1 else 0
  refine σ.ports_le _ _ _ M (fun _ _ _ => by unfold M; split <;> simp) ?_ _ _ _ ?_
  · intro i j n hn
    unfold M at hn
    split at hn
    · rename_i he
      simp [bothFee, fee, he.2, Nat.cast_sub he.1.2]; ring
    · contradiction
  rintro j ⟨f, g⟩ -
  let m := fun i => (j i).1
  let k := fun i => (j i).2
  have prod (n : ι → ℕ) : ∏ i, M i (j i) (n i) =
      if (allowed R.q m ∧ k ≤ m) ∧ n = m-k then 1 else 0 := by
    simp only [M, Finset.prod_boole, Finset.mem_univ, forall_const, forall_and]
    congr 1
    rw [forall_comm]
    rw [funext_iff]
    rfl
  simp_rw [prod]
  constructor
  · refine (Set.finite_singleton (m-k)).subset fun n hn => ?_
    by_contra! h
    exact hn (by simp [show n ≠ m-k from h])
  rw [finsum_eq_single _ (m-k) (fun n hn => by simp [hn]), extract_mon _ m k]
  split <;> simp_all only [id_eq, and_self, and_true, ↓reduceIte, one_mul, map_zero, zero_mul]

theorem root_taps (σ : Stage E K) (i : ι) :
    Taps σ (R.extend σ.b s) x (X i) (R.o i) := by
  have h : Free σ.p (R.extend σ.b s) x (R.taps σ.b X) := by
    intro z
    rw [mul_comm x, mul_assoc]
    exact R.root_le _ _ σ
  exact h.trans_del (.del_finset_prod (fun _ _ => σ.tap_del _ _ _))
    (Free.of_mem (Finset.mem_univ i) (σ.tap_self _ _ _))

theorem base_taps (σ : Stage E K) (y : Sheet E (MvPolynomial ι K)) (i : ι) :
    Taps σ (R.base K σ.b) y (X i) (R.o i) := by
  rw [base_eq]
  exact R.root_taps _ _ _ _

end Roots
end OAI.NumberTheory.Langlands.Bose
