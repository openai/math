module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu

/-!
# Cardinality bound by devissage on exponent
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu

set_option autoImplicit false

open CategoryTheory

variable {k l m : ℕ} [NeZero k] [NeZero l] [NeZero m]

lemma short (X : Spc) (e : k*l=m) :
    Sh.SES (incl X (show k ∣ m from ⟨_,e.symm⟩))
      (down X (show l ∣ m from ⟨_,e.symm.trans (mul_comm ..)⟩)) := by
  have eq : m/l = k := by rw [← e, Nat.mul_div_cancel _ (NeZero.pos _)]
  intro p
  constructor
  · intro x y h
    apply read_injective k p
    simpa only [read_incl] using congrArg (read m p) h
  · intro y
    constructor
    · intro h
      have t : k • read m p y = 0 := by
        simpa only [read_down,eq,map_zero] using congrArg (read l p) h
      exact ⟨pack k p _ t, read_injective m p (read_incl ..)⟩
    · rintro ⟨x,rfl⟩
      apply read_injective l p
      rw [map_zero,read_down,read_incl,eq,torsion]
  · intro z
    obtain ⟨b,h⟩ := IsAlgClosed.exists_pow_nat_eq
      (read l p z).toMul.val (NeZero.pos k)
    have nz : b ≠ 0 := fun r => (read l p z).toMul.ne_zero (by rw [← h,r,zero_pow (NeZero.ne k)])
    let y := Additive.ofMul (Units.mk0 b nz)
    have hy : k • y = read l p z := Additive.toMul.injective (Units.ext h)
    have t : m • y = 0 := by rw [← e, mul_comm, mul_smul, hy, torsion]
    exact ⟨pack m p y t, read_injective l p ((read_down ..).trans (eq.symm ▸ hy))⟩

private lemma bound {A B C : Ab} {f : A →+ B} {g : B →+ C} (h : Function.Exact f g)
    (a : Finite A) (c : Finite C) : Finite B ∧ Nat.card B ≤ Nat.card A * Nat.card C := by
  let s : C → B := Function.invFun g
  have hs b : g (s (g b)) = g b := Function.invFun_eq ⟨_,rfl⟩
  have surj : Function.Surjective (fun x : A × C => f x.1 + s x.2) := by
    intro b
    obtain ⟨x,hx⟩ := (h (b - s (g b))).mp (by rw [map_sub,hs,sub_self])
    exact ⟨(x,g b), eq_sub_iff_add_eq.mp hx⟩
  rw [← Nat.card_prod]
  exact ⟨Finite.of_surjective _ surj,Nat.card_le_card_of_surjective _ surj⟩

variable {X : Spc} {i : ℕ}

lemma powerBound (fin : Finite ((Mu X k).H i)) (n : ℕ) :
    Finite ((Mu X (k^(n+1))).H i) ∧
      Nat.card ((Mu X (k^(n+1))).H i) ≤ Nat.card ((Mu X k).H i) ^ (n+1) := by
  induction n with
  | zero =>
    -- dependent power
    simpa using (And.intro fin (le_refl (Nat.card ((Mu X k).H i))))
  | succ n ih =>
    have b := bound ((short X (pow_succ k (n+1)).symm).exact_middle i) ih.1 fin
    rw [pow_succ (Nat.card _) _]
    exact ⟨b.1, b.2.trans (Nat.mul_le_mul_right _ ih.2)⟩

lemma powerVanish (h : Subsingleton ((Mu X k).H i)) (n : ℕ) :
    Subsingleton ((Mu X (k^(n+1))).H i) := by
  obtain ⟨_,b⟩ := powerBound (inferInstance : Finite ((Mu X k).H i)) n
  rw [Nat.card_unique (α := (Mu X k).H i),one_pow] at b
  have t : Function.Injective (fun _ : Unit => (0 : ((Mu X (k^(n+1))).H i))) :=
    Function.injective_of_subsingleton _
  exact (t.bijective_of_nat_card_le (by simpa using b)).2.subsingleton

lemma powerBasis (fin : Finite ((Mu X k).H i))
    (hc : Nat.card ((Mu X k).H i) ≤ k)
    (n : ℕ) (z : (Mu X (k^(n+1))).H i)
    (full : ∀ a : ℕ, a • z = 0 → k^(n+1) ∣ a) :
    Function.Bijective (fun a : Fin (k^(n+1)) => a.val • z) := by
  have strict (a b : Fin (k^(n+1))) (h : a < b)
      (e : a.val • z = b.val • z) : False := by
    have d := full (b.val-a.val) (by
      apply add_right_cancel (b := a.val • z)
      rw [zero_add, ← add_smul, Nat.sub_add_cancel (show a.val ≤ b.val from h.le), e])
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) d).not_gt
      ((Nat.sub_le ..).trans_lt b.isLt)
  obtain ⟨_,b⟩ := powerBound fin n
  refine Function.Injective.bijective_of_nat_card_le
    (fun x y e => le_antisymm (not_lt.mp (fun h => strict y x h e.symm))
      (not_lt.mp (fun h => strict x y h e))) ?_
  simpa only [Nat.card_fin] using b.trans (Nat.pow_le_pow_left hc _)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu
