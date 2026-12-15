module

public import OAI.NumberTheory.Beal.Segre.Mesh
public import OAI.NumberTheory.Beal.Segre.Coefficients
public import OAI.NumberTheory.Beal.ScaledModel.Rate
import OAI.NumberTheory.Beal.Segre.Content

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open OAI.NumberTheory.Transcendence.Arith Cone Degree Real Filter

variable {n : ℕ}

section
variable (L : PriceModel) {X : Type}

/-- Energy discount by closed leg synthesis (`z` is the scaled input). -/
private lemma closed_discount {A : Leg L X} (hA : A.Closed)
    (e : ℝ) (z : Bool × Fin n → X → L.K) (hz : ∀ i, z i ∈ A.space)
    (hc : ∀ i : Fin (2*n-1), L.scl (-e) • coeff z i ∈ A.space)
    (k : Bool × Fin n → ℕ) :
    L.scl (-(e * segreCount k)) • ∏ i, z i ^ k i ∈ A.space := by
  apply L.shrink (b := L.scl (-e) ^ segreCount k)
  · rw [L.av_scl, map_pow, L.av_scl, neg_neg, neg_neg, ← exp_nat_mul, mul_comm]
  let r : X → L.K := fun _ => L.scl (-e)
  have p := synthesize hA.subring z hz r hc k (d := segreCount k) le_rfl
  exact p

private lemma scaled_coeff (x : Bool × Fin n → X → L.K) (u : L.K) (j : ℕ) :
    coeff (fun i => u • x i) j = u^2 • coeff x j := by
  unfold coeff
  simp_rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  split
  · rw [smul_mul_smul_comm, sq]
  · rw [smul_zero]

private lemma has_power_term {I : Type} [Fintype I] [Finite X]
    (y : I → X → L.K) (hy : ∀ i x, y i x ∈ L.int)
    {s : ℝ} (hs : 0 ≤ s) (i : I) :
    L.scl s • y i ∈ (∑ j, Leg.power L (L.scl s • y j)).space := by
  apply Leg.le_iff.mp (Finset.single_le_sum (fun _ _ => Leg.nonneg _) (Finset.mem_univ i))
  exact Leg.mem_power (fun x => L.int.mul_mem (L.scl_mem_int.mpr hs) (hy i x))

private lemma bonus_at_line [Finite X] (x : Bool × Fin n → X → L.K)
    (hx : ∀ i z, x i z ∈ L.int) (hc : ∀ i z, coeff x i z ∈ L.int)
    (s so' e : ℝ) (hs : 0 ≤ s) (ho : 0 ≤ so') (he : so' = 2*s-e)
    (k : Bool × Fin n → ℕ) :
    L.scl (-(e * segreCount k)) • ∏ i, (L.scl s • x i) ^ k i ∈
      ((∑ i, Leg.power L (L.scl s • x i)) +
        (∑ j : Fin (2*n-1), Leg.power L (L.scl so' • coeff x j))).space := by
  apply closed_discount L
  · exact (Leg.Closed.sum (fun _ _ => Leg.closed_power ..)).add
      (Leg.Closed.sum (fun _ _ => Leg.closed_power ..))
  · exact fun i => Leg.le_add_left _ _ (has_power_term L x hx hs i)
  · intro j
    apply Leg.le_add_right
    rw [scaled_coeff, smul_smul]
    apply L.shrink _ (has_power_term L (fun j : Fin (2*n-1) => coeff x j) (fun _ => hc _) ho j)
    rw [map_mul, map_pow, L.av_scl, L.av_scl, L.av_scl,
      ← exp_nat_mul, ← exp_add, exp_le_exp, he]
    push_cast
    exact le_of_eq (by ring)

end

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ)

/-- Exact convolution lift for the multi-input space. -/
def convLift (n : ℕ) (z : Z.ι) (k : ℕ) : (Bool × Fin n → Z.R z) → Z.B :=
  coeff (fun i x => (Z.lab z.1).lift z.2 (x i)) k

lemma convLift_spec (z : Z.ι) (k : ℕ) (x : Bool × Fin n → Z.R z) :
    convLift Z n z k x ∈ (Z.lab z.1).S z.2 ∧
      Z.red z (convLift Z n z k x) = coeff x k := by
  let L := Z.lab z.1
  let y (i) : L.S z.2 := ⟨L.lift z.2 (x i), L.lift_mem _⟩
  have he : convLift Z n z k x = (coeff y k).val := by
    change Pi.evalRingHom _ x (convLift Z n z k) = (L.S z.2).subtype (coeff y k)
    rw [convLift, map_coeff, map_coeff]
    rfl
  rw [he]
  refine ⟨(coeff y k).prop, (L.red_coe _).trans ?_⟩
  rw [map_coeff, show (fun i => L.π z.2 (y i)) = x from funext fun i =>
    (L.red_coe _).symm.trans (L.red_lift (x i))]

namespace Mesh
variable (M : Mesh)

/-- The trial legs: input powers together with discounted exact-convolution powers. -/
def trialLegs (n : ℕ) : Legs M.J (Bool × Fin n) Z.lab :=
  fun z j =>
    let L := (Z.lab z.1).lab
    plain Z.lab Z.b (fun _ => M.s) z j +
      ∑ k : Fin (2*n-1), Leg.power L (L.scl (M.so j / Z.b z.1) • convLift Z n z k)

lemma bonus (n : ℕ) :
    Bonus Z.u Z.lab Z.b (fun _ => M.s) (M.trialLegs Z n)
      (fun z j k => M.e j / Z.b z * segreCount k) :=
  Eventually.of_forall fun z j k =>
    bonus_at_line (X := Bool × Fin n → Z.R z) (n := n) (Z.lab z.1).lab
      (fun i x => (Z.lab z.1).lift z.2 (x i))
      (fun i x => (Z.lab z.1).lift_av (x i))
      (fun i x => (Z.lab z.1).av_le_one_of_mem (convLift_spec Z z i x).1)
      (M.s j / Z.b z.1) (M.so j / Z.b z.1) (M.e j / Z.b z.1)
      (div_nonneg (M.spos j).le (Z.b_pos _).le)
      (div_nonneg (M.sopos j).le (Z.b_pos _).le)
      (by rw [so, sub_div, mul_div_assoc]) k

end Mesh
end OAI.NumberTheory.Beal.Segre
