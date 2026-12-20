module
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The digit argument

An additive lemma applied to restriction Pic(X) → Pic(D), where
A/ℓ finite and B is detected by degree up to torsion.
-/

@[expose] public section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {ℓ : ℕ}

private lemma digits (hℓ : 2 ≤ ℓ)
    {m : ℕ} (f : A →+ ℤ) (d : Fin m → A)
    (h : ∀ a, f a = 0 → ∃ i b, f b = 0 ∧ a = d i + ℓ • b)
    (t : ℕ) (a : A) (ha : f a = 0) :
    ∃ (v : Fin m → Fin (ℓ^t)) (b : A),
      a = (∑ i, (v i).val • d i) + ℓ^t • b := by
  induction t generalizing a with
  | zero =>
    rw [pow_zero]
    exact ⟨fun _ => 0, a, by simp⟩
  | succ t ih =>
    obtain ⟨i,b,hb,rfl⟩ := h a ha
    obtain ⟨v,b,rfl⟩ := ih b hb
    rw [pow_succ']
    have bd (j : Fin m) :
        (if i = j then 1 else 0) + ℓ * (v j).val < ℓ * ℓ ^ t :=
      calc
        _ < ℓ * ((v j).val+1) := by rw [Nat.mul_succ]; split <;> omega
        _ ≤ _ := Nat.mul_le_mul_left _ (v j).isLt
    refine ⟨fun j => ⟨_,bd j⟩,b,?_⟩
    simp only [add_smul,mul_smul,smul_add,Finset.smul_sum,Finset.sum_add_distrib,
      ite_smul,one_smul,zero_smul]
    simp [add_assoc]

private lemma reps [Finite C] (hℓ : 2 ≤ ℓ)
    (g : A →+ C) (hg : ∀ a, g a = 0 → ∃ b, ℓ • b = a)
    (f : A →+ ℤ) :
    ∃ (m : ℕ) (d : Fin m → A), (∀ i, f (d i) = 0) ∧
      ∀ a, f a = 0 → ∃ i b, f b = 0 ∧ a = d i + ℓ • b := by
  let H := {c : C // ∃ a, g a = c ∧ f a = 0}
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin H
  choose d hd hf using fun i => (e.symm i).2
  refine ⟨m,d,hf,fun a ha => ?_⟩
  obtain ⟨i,hi⟩ := e.symm.surjective ⟨g a,a,rfl,ha⟩
  obtain ⟨b,hb⟩ := hg (a - d i) (by rw [map_sub,hd,hi]; exact sub_self _)
  refine ⟨i,b,?_,by rw [hb]; abel⟩
  have h := congrArg f hb
  rw [map_nsmul,nsmul_eq_mul,map_sub,hf,ha,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by omega)

private lemma correct (f : A →+ ℤ) (H : A) (d : ℕ) (deg : f H = d)
    (n r : ℕ) (hr : r.Coprime n) (x : A) (hx : (n : ℤ) ∣ f x) :
    ∃ a b, f a = 0 ∧ d • x = r • a + n • b := by
  obtain ⟨c,hc⟩ := hx
  let y := d • x - n • (c • H)
  have hy : f y = 0 := by
    dsimp [y]
    rw [map_sub,map_nsmul,map_nsmul,map_zsmul,deg,hc,
      nsmul_eq_mul,nsmul_eq_mul,zsmul_eq_mul,Int.cast_id,
      mul_comm c, mul_left_comm (n : ℤ),sub_self]
  obtain ⟨u,v,h⟩ := hr.isCoprime
  refine ⟨u • y, v • y + c • H, by rw [map_zsmul,hy,smul_zero], ?_⟩
  have e := congrArg (· • y) h
  rw [add_smul,mul_comm u,mul_comm v,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,
    one_smul] at e
  rw [smul_add,← add_assoc,e]
  exact (sub_add_cancel ..).symm

lemma lattice_digits [Finite C] (hℓ : 2 ≤ ℓ)
    (g : A →+ C) (hg : ∀ a, g a = 0 → ∃ b, ℓ • b = a)
    (j : A →+ B) (degree : B →+ ℤ)
    (tors : ∀ b, degree b = 0 → IsOfFinAddOrder b)
    (H : A) (pos : 0 < degree (j H)) :
    ∃ (m : ℕ) (L : Fin m → A) (c : ℕ), (∀ i, j (L i) = 0) ∧ 0 < c ∧
      ∀ t r : ℕ, r.Coprime (ℓ^t) →
      ∀ x y, ℓ^t • y = j x →
      ∃ (v : Fin m → Fin (ℓ^t)) (b : A),
        c • x = r • (∑ i, (v i).val • L i) + ℓ^t • b := by
  let d := (degree (j H)).toNat
  let f := degree.comp j
  have deg : f H = d := (Int.toNat_of_nonneg pos.le).symm
  obtain ⟨m,h,hh,gen⟩ := reps hℓ g hg f
  have t : IsOfFinAddOrder (fun i => j (h i)) := .pi fun i => tors _ (hh i)
  obtain ⟨e,ep,ht⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp t
  refine ⟨m,fun i => e • h i,e*d,?_,Nat.mul_pos ep (by omega),?_⟩
  · intro i
    rw [map_nsmul]
    exact congrFun ht i
  intro t r hr x y hy
  obtain ⟨a,b,ha,hx⟩ := correct f H d deg _ _ hr x
    ⟨degree y, by change degree (j x) = _; rw [← hy,map_nsmul,nsmul_eq_mul]⟩
  obtain ⟨v,z,rfl⟩ := digits hℓ f h gen t a ha
  have eq :
      (∑ i, (v i).val • (e • h i)) = e • (∑ i, (v i).val • h i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)
  refine ⟨v,e • (r • z + b),?_⟩
  rw [mul_smul,hx,smul_add r,smul_comm r (ℓ^t), add_assoc, ← smul_add (ℓ^t),
    eq, smul_comm r e, smul_comm (ℓ^t) e, ← smul_add]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat
