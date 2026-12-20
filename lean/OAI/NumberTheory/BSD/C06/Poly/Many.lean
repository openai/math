module

public import OAI.NumberTheory.BSD.C06.Poly.Tail
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Formulas in many blocks

Duality, propagation of multilinear identities from the tail,
and split/Leibniz rules in many blocks with operators.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.EP

open Filter
open scoped ComplexOrder

private lemma shift_affine {x : MarkRow} (hx : SqRow x) (W : Width) (t : ℝ) :
    shift (W + t • FMat.outer x) =
      shift W + t • (shift (W + FMat.outer x) - shift W) := by
  ext P V
  simp only [add_smul, smul_assoc, sub_smul, Poly.add_apply, Poly.smul_apply,
    Poly.sub_apply, shift_apply', ← add_assoc, P.affine hx]

/-- `Poly` is naturally the vector space dual of `Op`. -/
def opDual : Poly ≃ₗ[ℝ] (Op →ₗ[ℝ] ℝ) where
  toFun P := {
    toFun a := (a • P) 0
    map_add' := fun _ _ => by rw [add_smul, Poly.add_apply]
    map_smul' := fun r a => by rw [smul_assoc, Poly.smul_apply]; rfl
  }
  invFun f := Poly.mk (fun W => f (shift W)) {
    project := fun W => congrArg f (shift_project W)
    affine := fun _ hx W t => by rw [shift_affine hx, map_add, map_smul, map_sub, smul_eq_mul]
  }
  map_add' P Q := by ext a; exact (congrArg (· 0) (smul_add a P Q)).trans (Poly.add_apply ..)
  map_smul' r P := by ext a; exact (congrArg (· 0) (smul_comm a r P)).trans (Poly.smul_apply ..)
  left_inv P := by ext W; rw [Poly.mk_apply]; exact (shift_apply W P 0).trans (by rw [add_zero])
  right_inv f := by
    apply LinearMap.ext
    intro a
    induction a using Op.linear_induction with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, ha, hb, map_add]
    | smul r a ha => rw [map_smul, ha, map_smul]
    | shift W => exact (shift_apply W _ 0).trans (by rw [add_zero, Poly.mk_apply])

lemma opDual_apply (P : Poly) (a : Op) : opDual P a = (a • P) 0 := rfl
@[simp] lemma opDual_shift (P : Poly) (W : Width) : opDual P (shift W) = P W := by
  rw [opDual_apply, shift_apply, add_zero]

section
variable {s : Scope} {a : Op}

theorem Samples.functional {A : Set Width} (h : Samples s A) {f g : Op →ₗ[ℝ] ℝ}
    (he : ∀ W ∈ A, f (shift W) = g (shift W)) (ha : a.On s) : f a = g a := by
  obtain ⟨P, rfl⟩ := opDual.surjective f
  obtain ⟨Q, rfl⟩ := opDual.surjective g
  simp only [opDual_shift] at he
  exact ha.congr_zero (fun _ => h.agree he)

end

section
variable {ι : Type*} {s : ι → Scope} {a : ι → Op}

theorem multi_of_samples [Finite ι] {S : ι → Set Width}
    (h : ∀ i, Samples (s i) (S i)) {f g : MultilinearMap ℝ (fun _ : ι => Op) ℝ}
    (he : ∀ W : ι → Width, (∀ i, W i ∈ S i) →
      f (fun i => shift (W i)) = g (fun i => shift (W i)))
    (ha : ∀ i, (a i).On (s i)) : f a = g a := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ u : Finset ι, ∀ b : ι → Op,
      (∀ i ∈ u, (b i).On (s i)) →
      (∀ i ∉ u, ∃ W ∈ S i, b i = shift W) → f b = g b from
    this Finset.univ a (fun i _ => ha i) (by simp)
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro b _ hb
    simp only [Finset.notMem_empty, not_false_eq_true, forall_true_left] at hb
    choose W hw e using hb
    rw [funext e]
    exact he W hw
  | @insert i u hi ih =>
    intro b hon hb
    rw [← Function.update_eq_self i b]
    refine (h i).functional (f := f.toLinearMap b i) (g := g.toLinearMap b i) ?_
      (hon i (Finset.mem_insert_self ..))
    intro W hw
    apply ih
    · intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact hon j (Finset.mem_insert_of_mem hj)
    · intro j hj
      by_cases e : j = i
      · subst j
        exact ⟨_, hw, Function.update_self ..⟩
      rw [Function.update_of_ne e]
      exact hb j (by simp [e, hj])

theorem multi_of_tail [Finite ι] {f g : MultilinearMap ℝ (fun _ : ι => Op) ℝ}
    (he : ∀ᶠ W in pi (fun i => tail (s i)),
      f (fun i => shift (W i)) = g (fun i => shift (W i)))
    (ha : ∀ i, (a i).On (s i)) : f a = g a := by
  obtain ⟨_, S, hS, e⟩ := mem_pi'.mp he
  exact multi_of_samples (fun i => samples_of_tail (hS i)) (fun _ hw => e (fun i _ => hw i)) ha

variable [Fintype ι]

theorem sum_prod_of_tail {κ : Type*} [Fintype κ] {P : Poly} {Q : κ → ι → Poly}
    (he : ∀ᶠ W in pi (fun i => tail (s i)),
      P (∑ i, W i) = ∑ j, ∏ i, Q j i (W i))
    (ha : ∀ i, (a i).On (s i))
    {W : ι → Width} (hw : ∀ i, (W i).In (s i)) :
    ((∏ i, a i) • P) (∑ i, W i) = ∑ j, ∏ i, (a i • Q j i) (W i) := by
  let f := (opDual P).compMultilinearMap (MultilinearMap.mkPiAlgebra ℝ ι Op)
  let g := ∑ j, (MultilinearMap.mkPiAlgebra ℝ ι ℝ).compLinearMap (fun i => opDual (Q j i))
  have fg : ∀ᶠ W in pi (fun i => tail (s i)),
      f (fun i => shift (W i)) = g (fun i => shift (W i)) := by
    simpa only [f, g, sum_apply, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      ← shift_sum, opDual_shift] using he
  have h := multi_of_tail fg (a := fun i => shift (W i) * a i)
    (fun i => .mul (.shift (hw i)) (ha i))
  simpa only [f, g, sum_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Finset.prod_mul_distrib, ← shift_sum, opDual_apply, mul_smul, shift_apply, add_zero] using h

def SplitMany (s : ι → Scope) (P : Poly) (Q : ι → Poly) : Prop :=
  ∀ W : ι → Width, (∀ i, (W i).In (s i)) → P (∑ i, W i) = ∏ i, Q i (W i)

theorem SplitMany.ops_of_tail {P : Poly} {Q : ι → Poly}
    (he : ∀ᶠ W in pi (fun i => tail (s i)), P (∑ i, W i) = ∏ i, Q i (W i))
    (ha : ∀ i, (a i).On (s i)) :
    SplitMany s ((∏ i, a i) • P) (fun i => a i • Q i) := by
  intro W hw
  simpa only [Fintype.sum_unique] using
    sum_prod_of_tail (P := P) (Q := fun _ : Unit => Q)
      (by simpa only [Fintype.sum_unique] using he) ha hw

theorem SplitMany.of_tail {P : Poly} {Q : ι → Poly}
    (he : ∀ᶠ W in pi (fun i => tail (s i)), P (∑ i, W i) = ∏ i, Q i (W i)) :
    SplitMany s P Q := by
  simpa only [Finset.prod_const_one, one_smul] using
    SplitMany.ops_of_tail he (a := fun _ => 1) (fun _ => .one)

omit [Fintype ι] in
theorem eventually_pi_tail [Finite ι] {p : ι → Width → Prop}
    (h : ∀ i, ∀ᶠ V in tail (s i), p i V) :
    ∀ᶠ W in pi (fun i => tail (s i)), ∀ i, p i (W i) :=
  eventually_all.mpr (fun i => (tendsto_pi.mp tendsto_id i).eventually (h i))

theorem SplitMany.ops {P : Poly} {Q : ι → Poly} (h : SplitMany s P Q)
    (ha : ∀ i, (a i).On (s i)) :
    SplitMany s ((∏ i, a i) • P) (fun i => a i • Q i) :=
  .ops_of_tail ((eventually_pi_tail (fun _ => eventually_goodWidthIn _)).mono
    (fun W hw => h W (fun i => (hw i).2))) ha

/-- A product-rule split formula (P the total degree polynomial,
D the factor degrees, R the factor ranks). -/
def LeibnizMany [DecidableEq ι] (s : ι → Scope) (P : Poly) (D R : ι → Poly) : Prop :=
  ∀ W : ι → Width, (∀ i, (W i).In (s i)) →
    P (∑ i, W i) = ∑ i, D i (W i) * ∏ j ∈ Finset.univ.erase i, R j (W j)

section
variable [DecidableEq ι] {P : Poly} {D R : ι → Poly}

private theorem prod_ite_fun {f : ι → Poly → ℝ} {i : ι} :
    (∏ j, f j (if j = i then D j else R j)) =
      f i (D i) * ∏ j ∈ Finset.univ.erase i, f j (R j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
  exact congrArg (_ * ·) (Finset.prod_congr rfl
    (fun _ hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1]))

theorem LeibnizMany.ops_of_tail
    (he : ∀ᶠ W in pi (fun i => tail (s i)),
      P (∑ i, W i) = ∑ i, D i (W i) * ∏ j ∈ Finset.univ.erase i, R j (W j))
    (ha : ∀ i, (a i).On (s i)) :
    LeibnizMany s ((∏ i, a i) • P) (fun i => a i • D i) (fun i => a i • R i) := by
  intro W hw
  rw [sum_prod_of_tail (Q := fun i j => if j = i then D j else R j) _ ha hw]
  · exact Finset.sum_congr rfl (fun _ _ => prod_ite_fun (f := fun i Q => (a i • Q) (W i)))
  · exact he.mono (fun W h => h.trans (Finset.sum_congr rfl
      (fun _ _ => (prod_ite_fun (f := fun i Q => Q (W i))).symm)))

theorem LeibnizMany.of_tail
    (he : ∀ᶠ W in pi (fun i => tail (s i)),
      P (∑ i, W i) = ∑ i, D i (W i) * ∏ j ∈ Finset.univ.erase i, R j (W j)) :
    LeibnizMany s P D R := by
  simpa only [Finset.prod_const_one, one_smul] using
    LeibnizMany.ops_of_tail he (a := fun _ => 1) (fun _ => .one)

theorem LeibnizMany.ops (h : LeibnizMany s P D R) (ha : ∀ i, (a i).On (s i)) :
    LeibnizMany s ((∏ i, a i) • P) (fun i => a i • D i) (fun i => a i • R i) :=
  .ops_of_tail ((eventually_pi_tail (fun _ => eventually_goodWidthIn _)).mono
    (fun W hw => h W (fun i => (hw i).2))) ha

end

end

/-! ## Two blocks -/

def Leibniz (s t : Scope) (P D R E S : Poly) : Prop :=
  ∀ ⦃U V : Width⦄, U.In s → V.In t → P (U + V) = D U * S V + R U * E V

namespace Leibniz

variable {s t : Scope} {P D R E S : Poly} {a b : Op}

theorem symm (h : Leibniz s t P D R E S) : Leibniz t s P E S D R := by
  intro V U hv hu
  rw [add_comm, h hu hv, add_comm, mul_comm, mul_comm (D U)]

theorem of_tail
    (he : ∀ᶠ U in tail s, ∀ᶠ V in tail t, P (U + V) = D U * S V + R U * E V) :
    Leibniz s t P D R E S := by
  intro U V hu hv
  refine agree₂_of_tail (f := fun U V => P (U+V))
    (g := fun U V => D U * S V + R U * E V)
    (fun V => ⟨_, shift_apply' V P⟩) ?_
    (fun U => ⟨_, shift_apply U P⟩) ?_ he hu hv
  · exact fun V => ⟨S V • D + E V • R, fun U => by
      rw [Poly.add_apply, Poly.smul_apply, Poly.smul_apply, mul_comm, mul_comm (E V)]⟩
  · exact fun U => ⟨D U • S + R U • E, fun V => by
      rw [Poly.add_apply, Poly.smul_apply, Poly.smul_apply]⟩

theorem op_right (h : Leibniz s t P D R E S) (hb : b.On t) :
    Leibniz s t (b • P) D R (b • E) (b • S) := by
  intro U V hu hv
  calc
    _ = (b • (D U • S + R U • E)) V := by
      apply hb.congr
      intro W hw
      rw [add_assoc, h hu (hv.add hw), Poly.add_apply, Poly.smul_apply, Poly.smul_apply]
    _ = _ := by rw [smul_add, smul_comm b, smul_comm b, Poly.add_apply, Poly.smul_apply,
      Poly.smul_apply]

theorem op_left (h : Leibniz s t P D R E S) (ha : a.On s) :
    Leibniz s t (a • P) (a • D) (a • R) E S :=
  (h.symm.op_right ha).symm

theorem ops (h : Leibniz s t P D R E S) (ha : a.On s) (hb : b.On t) :
    Leibniz s t ((a * b) • P) (a • D) (a • R) (b • E) (b • S) := by
  rw [mul_smul]
  exact (h.op_right hb).op_left ha

theorem split (h : Leibniz s t P D R E S) (hz : E = 0) : Split s t P D S := by
  intro U V hu hv
  rw [h hu hv, hz, Poly.zero_apply, mul_zero, add_zero]

end Leibniz
end OAI.NumberTheory.BSD.EP
