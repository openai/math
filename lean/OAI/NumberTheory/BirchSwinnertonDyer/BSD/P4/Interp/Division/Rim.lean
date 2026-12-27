module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division.Passport

/-!
Mass near patch boundaries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open scoped BSD.Common.Analytic
open Propagation Module

variable {T : Tower} {G : GS ℚ} {ι : Type} [Fintype ι]
  {S U V : DivTable T} {D : Division T G} {b : Module.Basis ι ℤ G.betti}
  {σ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ} {n : ℕ+}


def cuts (n q : ℕ) := insert n ((Finset.range (n/q+1)).image (fun j => j*q))

def rim (n q r : ℕ) : Finset (Fin n) :=
  if q < n then
    (cuts n q).biUnion fun j =>
      (Finset.Icc (j-r) (j+r)).preimage Fin.val Fin.val_injective.injOn
  else ∅

lemma rim_card {n q : ℕ} (r : ℕ) :
    (rim n q r).card * q ≤ 3*(2*r+1)*n := by
  unfold rim
  split
  swap; · simp
  have hc : (cuts n q).card ≤ n/q+2 := (Finset.card_insert_le ..).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_range _)) 1)
  have hc' : (cuts n q).card * q ≤ 3*n :=
    (Nat.mul_le_mul_right q hc).trans (by linarith [Nat.div_mul_le_self n q])
  refine (Nat.mul_le_mul_right _ (Finset.card_biUnion_le_card_mul _ _ (2*r+1)
    (fun j _ => ?_))).trans ?_
  · refine (Finset.card_le_card_of_injOn Fin.val (fun x hx => Finset.mem_preimage.mp hx)
      Fin.val_injective.injOn).trans ?_
    rw [Nat.card_Icc]
    omega
  · rw [mul_right_comm, mul_right_comm 3]
    exact Nat.mul_le_mul_right _ hc'

lemma rim_stable {n q r : ℕ} (hq : 0 < q) {a c : Fin n} (ha : a ∉ rim n q r)
    {z : ℤ} (hz : |z| ≤ r)
    (he : (a.val:ℤ) + z ≡ c.val [ZMOD n]) :
    a.val/q = c.val/q := by
  by_cases h : q < n
  swap; · rw [Nat.div_eq_of_lt (show a.val < q by omega),Nat.div_eq_of_lt (show c.val < q by omega)]
  have far j (hj : j ∈ cuts n q) : a.val+r < j ∨ j+r < a.val := by
    by_contra! hc
    apply ha
    rw [rim,_root_.ite_eq_left h]
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_preimage.mpr (Finset.mem_Icc.mpr (by omega))⟩
  have h0 := far 0 (by
    rw [cuts]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0,by simp,zero_mul _⟩))
  have hn := far n (by simp [cuts])
  rw [abs_le] at hz
  rw [Int.ModEq,Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at he
  have key (x : Fin n) := far (x.val/q*q) (by
    rw [cuts]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨_,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right x.isLt.le)),rfl⟩))
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hq]
    have := Nat.div_mul_le_self a.val q
    specialize key a
    omega
  · rw [Nat.le_div_iff_mul_le hq]
    have := Nat.div_mul_le_self c.val q
    specialize key c
    omega

namespace Grid

def edge (A : D.Grid b σ U n) (q r : ℕ) : Set (U.Index n) :=
  {a | ∃ i, A.slot a i ∈ rim n q r}

lemma edge_cost [G.IsSemiAV] (A : D.Grid b σ U n) (q r : ℕ)
    (hq : 0 < q) {η : ℝ} (he : Fintype.card ι * (3 * (2 * (r:ℝ) + 1)) ≤ η*q) :
    ∑ a, (A.edge q r).indicator (fun a => (a.mult:ℝ)) a ≤ η * T.deg n := by
  let s := rim n q r
  let f (x : Fin n) : ℝ := if x ∈ s then 1 else 0
  have hf : ∑ x, f x = s.card := by simp [f]
  have gn i a : 0 ≤ f (A.slot a i) * a.mult := by unfold f; split <;> positivity
  refine le_trans (b:=∑ a, ∑ i, f (A.slot a i) * a.mult) (Finset.sum_le_sum (fun a _ => ?_)) ?_
  · by_cases h : a ∈ A.edge q r
    · rw [indicator_of_mem h]
      obtain ⟨i,hi⟩ := h
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => gn i a) (Finset.mem_univ i))
      rw [show f _ = 1 from _root_.ite_eq_left hi, one_mul]
    · rw [indicator_of_notMem h]
      exact Finset.sum_nonneg fun i _ => gn i a
  rw [Finset.sum_comm]
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < (n:ℕ) by exact_mod_cast n.pos)).mp
  rw [Finset.mul_sum]
  simp_rw [A.marginal _ f,hf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← mul_assoc,← mul_assoc ((n:ℕ):ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < q by exact_mod_cast hq)).mp
  calc
    _ ≤ Fintype.card ι * (3*(2*(r:ℝ)+1)*(n:ℕ)) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast rim_card (n:=n) (q:=q) r
    _ ≤ _ := by
      rw [← mul_assoc,mul_assoc ((n:ℕ):ℝ),mul_comm _ (η*(q:ℝ))]
      gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division.Grid
