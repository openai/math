module
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly.Sorter
open Equiv
open scoped Classical

variable {A X R T : Type} [Finite A]

private theorem rotate {n i : ℕ} (h : i+1 < n) :
    finRotate n ⟨i,by omega⟩ = ⟨i+1,h⟩ := by
  cases n with
  | zero => omega
  | succ n => exact finRotate_of_lt (by omega)

theorem belts (tag : A → T) :
    ∃ (σ : Perm A) (p : A → ℕ), (∀ a, p a ≤ Nat.card A) ∧ (∀ a, tag (σ a) = tag a) ∧
      ∀ s ≥ Nat.card A, ∀ a b, tag a = tag b →
        (σ ^ (s - p a)) a = (σ ^ (s - p b)) b := by
  let := Fintype.ofFinite A
  let D (t) := {a // tag a = t}
  let n t := Fintype.card (D t)
  let e t : D t ≃ Fin (n t) := Fintype.equivFin _
  let σ : Perm A := ofFiberEquiv (f:=tag) (g:=tag)
    fun t => (e t).symm.permCongr (finRotate _)
  let p a := (e (tag a) ⟨a,rfl⟩).val
  have hp (a) : p a ≤ Nat.card A := by
    rw [Nat.card_eq_fintype_card]
    exact (e _ ⟨a,rfl⟩).isLt.le.trans (Fintype.card_subtype_le _)
  have act (t a) (h : tag a = t) :
      σ a = ((e t).symm (finRotate _ (e t ⟨a,h⟩))).val := by subst t; rfl
  have path (t) (z : 0 < n t) (i : ℕ) (h : i < n t) :
      (σ ^ i) ((e t).symm ⟨0,z⟩).val = ((e t).symm ⟨i,h⟩).val := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Perm.mul_apply,ih (by omega),act t _ ((e t).symm ⟨i,by omega⟩).property]
      simp only [Subtype.coe_eta,apply_symm_apply,rotate h]
  refine ⟨σ,p,hp,fun a => ofFiberEquiv_map _ a, fun s hs a b h => ?_⟩
  have tag_pos : 0 < n (tag b) := Fin.pos (e _ ⟨b,rfl⟩)
  have run (t) (z : 0 < n t) (x) (g : tag x = t) :
      (σ ^ s) ((e t).symm ⟨0,z⟩).val = (σ ^ (s-p x)) x := by
    subst t
    conv_lhs => rw [← Nat.sub_add_cancel (show p x ≤ s from (hp x).trans hs)]
    rw [pow_add,Perm.mul_apply,path _ _ _ (e _ ⟨x,rfl⟩).isLt]
    simp [p]
  rw [← run _ tag_pos a h, ← run _ tag_pos b rfl]

variable {m : ℕ}

private theorem sub (p : ℕ) :
    ∃ σ : Perm (Fin m), ∀ i, p ≤ i.val → (σ i).val = i.val - p := by
  let S := {i : Fin m // p ≤ i.val}
  let f (i : S) : Fin m := ⟨i.val.val - p,by omega⟩
  have : Function.Injective f := by
    intro i j e
    have : i.val.val - p = j.val.val - p := congrArg Fin.val e
    have := i.property
    have := j.property
    exact Subtype.ext (Fin.ext (by omega))
  exact (Perm.exists_extending_pair Subtype.val f Subtype.val_injective this).imp
    fun σ g i h => congrArg Fin.val (g ⟨i,h⟩)

def pre (q : A → Perm (Fin m)) : Perm (A × Fin m × R) where
  toFun x := (x.1, q x.1 x.2.1, x.2.2)
  invFun x := (x.1, (q x.1).symm x.2.1, x.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

def dial (q : Fin m → Perm A) : Perm (A × Fin m × R) where
  toFun x := (q x.2.1 x.1, x.2)
  invFun x := ((q x.2.1).symm x.1, x.2)
  left_inv _ := by simp
  right_inv _ := by simp

/-- Sort together at each sufficiently high scratch value. -/
theorem path (e : X ≃ A × Fin m × R) (tag : A → T) (d : ℕ) (h : m ≤ 2^d) :
    ∃ (π : Perm X) (q : ℕ → Perm X),
      (∀ x, (e (π x)).1 = (e x).1) ∧ q 0 = 1 ∧
      (∀ k, ∃ α : Perm A, (∀ a, tag (α a) = tag a) ∧ ∀ x,
        q (k+1) x = q k x ∨
          q (k+1) x = e.symm.permCongr (α.prodCongr (Equiv.refl _)) (q k x)) ∧
      ∀ x y, Nat.card A ≤ (e x).2.1.val →
        tag (e x).1 = tag (e y).1 → (e x).2.1 = (e y).2.1 →
        (e (q d (π x))).1 = (e (q d (π y))).1 := by
  obtain ⟨σ,p,b,t,w⟩ := belts tag
  choose u drop using fun a => sub (m:=m) (p a)
  let π := e.symm.permCongr (pre u)
  let q (k : ℕ) := e.symm.permCongr (dial fun i => σ ^ (i.val % 2^k))
  have P x : e (π x) = ((e x).1,u (e x).1 (e x).2.1,(e x).2.2) := e.apply_symm_apply _
  have Q k x : e (q k x) = ((σ ^ ((e x).2.1.val % 2^k)) (e x).1,(e x).2) :=
    e.apply_symm_apply _
  refine ⟨π,q,fun x => by rw [P],Equiv.ext (fun x => e.injective (by simp [Q,Nat.mod_one])),fun k => ?_,?_⟩
  · have T n a : tag ((σ ^ n) a) = tag a := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ',Perm.mul_apply,t,ih]
    refine ⟨_,T (2^k),fun x => ?_⟩
    rcases Nat.mod_two_eq_zero_or_one ((e x).2.1.val / 2^k) with b|b
    · left
      exact e.injective (by rw [Q,Q,pow_succ,Nat.mod_mul,b,Nat.mul_zero,Nat.add_zero])
    · right
      change _ = e.symm ((σ ^ (2^k : ℕ)) (e (q k x)).1,(e (q k x)).2)
      apply e.injective
      rw [apply_symm_apply,Q,Q,pow_succ,Nat.mod_mul,b,Nat.mul_one,Nat.add_comm _ (2^k),
        pow_add,Perm.mul_apply]
  · have endpt x (g : Nat.card A ≤ (e x).2.1.val) :
        (e (q d (π x))).1 = (σ ^ ((e x).2.1.val - p (e x).1)) (e x).1 := by
      rw [Q,Nat.mod_eq_of_lt ((e (π x)).2.1.isLt.trans_le h),P]
      simpa using congrArg (fun k => (σ ^ k) (e x).1)
        (drop _ _ ((b (e x).1).trans g))
    intro x y g a z
    rw [endpt x g,endpt y (by rwa [← z]),← z]
    exact w _ g _ _ a

end OAI.NumberTheory.RankCircuits.Butterfly.Sorter
