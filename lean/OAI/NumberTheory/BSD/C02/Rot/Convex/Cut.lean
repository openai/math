module
public import OAI.NumberTheory.HeckeWeil.T.Norm.Op
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior

/-!
# Exterior splitting with an operator norm bound

We adapt ERH/Price/Joint/Cut to keep sparsity information about
the creation and contraction maps. This gives an operator charge loss
only O(c log A) (where c = Tariff.c and A is the leg alphabet size),
even though the exterior dimensions can be exponential in A.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Couple

open HeckeWeil.T Transcendence.Tensor
open scoped Classical

variable {K X Y A B R : Type} [Field K] (C : Tariff K)

@[expose] public def Cut (d c : ℝ) (T : A × Y → K)
    (U : (A × Y) × R × R → K) : Prop :=
  ∃ (B : Type) (_ : Finite B) (_ : Nonempty B)
    (M : Matrix ((A × Y) × R × R) ((A × Y) × B × B) K),
    d * (Real.log (Nat.card B) - Real.log (Nat.card R)) ≤ c ∧
    C.feeOp M ≤ ↑(4 * C.c * Real.log (Nat.card A)) ∧
    U = mv M (tmul T (wire B K)) ∧
    ∀ {S : Type} (L : Layout S Y) (x z : S),
      IsLocal (((.atom z A : Layout ..).prod L).prod (.wire x z B))
        (((.atom x A : Layout ..).prod L).prod (.wire x z R)) M

@[expose] public def flipWire (V : X × R × R → K) : X × R × R → K :=
  fun i => V (i.1, i.2.swap)

-- Compare HW.T.Tariff.feeOp_sum in T/Core/Continuous
theorem fee [Finite X] [Finite Y] {I : Type} [Fintype I] [Nonempty I]
    (M : Matrix Y X K) (col : Y → X → I)
    (hr : ∀ y x z, col y x = col y z → M y x ≠ 0 → M y z ≠ 0 → x = z)
    (hc : ∀ y z x, col y x = col z x → M y x ≠ 0 → M z x ≠ 0 → y = z)
    (hs : ∀ y x, C.scalar (M y x) ≤ 0) :
    C.feeOp M ≤ ↑((C.c + C.c) * Real.log (Fintype.card I)) := by
  let D (i : I) : Matrix Y X K := fun y x => if col y x = i then M y x else 0
  have nz i y x (h : D i y x ≠ 0) : col y x = i ∧ M y x ≠ 0 := by
    simpa [D] using h
  have hD i : C.feeOp (D i) ≤ 0 := by
    apply C.feeOp_sparse
    · intro y x z hx hz
      obtain ⟨hx₁, hx₂⟩ := nz i _ _ hx
      obtain ⟨hz₁, hz₂⟩ := nz i _ _ hz
      exact hr _ _ _ (hx₁.trans hz₁.symm) hx₂ hz₂
    · intro y z x hy hz
      obtain ⟨hy₁, hy₂⟩ := nz i _ _ hy
      obtain ⟨hz₁, hz₂⟩ := nz i _ _ hz
      exact hc _ _ _ (hy₁.trans hz₁.symm) hy₂ hz₂
    · intro y x
      dsimp only [D]; split; exact hs ..; simp
  refine (C.feeOp_le ..).mpr fun T => ?_
  have e : mv M T = ∑ i, mv (D i) T := by
    let := Fintype.ofFinite X
    funext y
    simp only [mv_apply, Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [D, ite_mul]
  rw [e, ← ExtendedRiemannHypothesis.soft_const]
  exact (C.mass_sum _).trans (ExtendedRiemannHypothesis.soft_mono (add_nonneg C.c_nonneg C.c_nonneg)
    fun i => (C.mass_mv ..).trans (add_le_of_nonpos_right (hD i)))

structure Sparse (f : X → Y → K) : Prop where
  row : ∀ {x y z}, f x y ≠ 0 → f x z ≠ 0 → y = z
  col : ∀ {x z y}, f x y ≠ 0 → f z y ≠ 0 → x = z
  bound : ∀ x y, C.scalar (f x y) ≤ 0

variable [Fintype A] [Nonempty A] [Finite Y]

set_option backward.isDefEq.respectTransparency false in
theorem diagram [Finite R] [Fintype B] [Nonempty B] {d c : ℝ}
    {T : A × Y → K} {U : (A × Y) × R × R → K}
    (f g : A → R → B → K)
    (hf : ∀ i, Sparse C (f i)) (hg : ∀ j, Sparse C (g j))
    (hd : d * (Real.log (Nat.card B) - Real.log (Nat.card R)) ≤ c)
    (h : ∀ i y s t, U ((i,y),s,t) =
      ∑ j, T (j,y) * (∑ k, f i s k * g j t k)) :
    Cut C d c T U := by
  let M : Matrix ((A × Y) × R × R) ((A × Y) × B × B) K :=
    fun p q => (if p.1.2 = q.1.2 then 1 else 0) * (f p.1.1 p.2.1 q.2.1 * g q.1.1 p.2.2 q.2.2)
  have nz p q (h : M p q ≠ 0) :
      p.1.2 = q.1.2 ∧ f p.1.1 p.2.1 q.2.1 ≠ 0 ∧ g q.1.1 p.2.2 q.2.2 ≠ 0 := by
    simpa [M] using h
  refine ⟨B, inferInstance, inferInstance, M, hd, ?_, ?_, ?_⟩

  · have ef : 4 * C.c * Real.log (Nat.card A) =
          (C.c + C.c) * Real.log (Fintype.card (A × A)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
      ring
    rw [ef]
    apply fee C M (fun p q => (p.1.1,q.1.1))
    · rintro p ⟨⟨j,y⟩,k,l⟩ ⟨⟨j',y'⟩,k',l'⟩ he h₁ h₂
      obtain rfl : j = j' := congrArg Prod.snd he
      obtain ⟨e,h₃,h₄⟩ := nz _ _ h₁
      obtain ⟨e',h₅,h₆⟩ := nz _ _ h₂
      exact Prod.ext (Prod.ext rfl (e.symm.trans e'))
        (Prod.ext ((hf _).row h₃ h₅) ((hg _).row h₄ h₆))
    · rintro ⟨⟨i,y⟩,s,t⟩ ⟨⟨i',y'⟩,s',t'⟩ q he h₁ h₂
      obtain rfl : i = i' := congrArg Prod.fst he
      obtain ⟨e,h₃,h₄⟩ := nz _ _ h₁
      obtain ⟨e',h₅,h₆⟩ := nz _ _ h₂
      exact Prod.ext (Prod.ext rfl (e.trans e'.symm))
        (Prod.ext ((hf _).col h₃ h₅) ((hg _).col h₄ h₆))
    · intro p q
      simp only [M, C.scalar_mul]
      exact add_nonpos (by split <;> simp)
        (add_nonpos ((hf _).bound ..) ((hg _).bound ..))

  · let := Fintype.ofFinite Y
    funext ⟨⟨i,y⟩,s,t⟩
    simp [mv_apply, Fintype.sum_prod_type, M, wire, h, ← Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm ..
  · intro S L x z
    refine Layout.Pure.mul (Layout.pure_eq (M := L) (fun _ _ _ h => h.1.1.2)
      (fun _ _ _ h => h.2.1.2)) (Layout.Pure.mul
        (Layout.At.pure (s := x) ?_) (Layout.At.pure (s := z) ?_))
    · intro p q he
      dsimp only
      rw [he.1.1.1 rfl, he.1.2.1 rfl, he.2.2.1 rfl]
    · intro p q he
      dsimp only
      rw [he.2.1.1 rfl, he.1.2.2 rfl, he.2.2.2 rfl]

open ExtendedRiemannHypothesis.Price.Joint
variable {Q b : ℕ}

lemma sparse_create (i : Fin Q) : Sparse C (create (b := b) K i) := by
  have nz {x : Level Q (b+1)} {y} (h : create K i x y ≠ 0) :
      x.val = insert i y.val ∧ x.val.erase i = y.val := by
    unfold create at h
    split at h
    case isTrue e => exact ⟨e.2, by rw [e.2, Finset.erase_insert e.1]⟩
    contradiction
  refine ⟨fun h h' => Subtype.ext ((nz h).2.symm.trans (nz h').2),
    fun h h' => Subtype.ext ((nz h).1.trans (nz h').1.symm), fun x y => ?_⟩
  simp only [create]; split <;> simp [sign, C.scalar_nonpos]

lemma sparse_contract (i : Fin Q) : Sparse C (contract (b := b) K i) := by
  have nz {x : Level Q b} {y} (h : contract K i x y ≠ 0) :
      x.val = y.val.erase i ∧ insert i x.val = y.val := by
    unfold contract at h
    split at h
    case isTrue e => exact ⟨e.2, by rw [e.2, Finset.insert_erase e.1]⟩
    contradiction
  refine ⟨fun h h' => Subtype.ext ((nz h).2.symm.trans (nz h').2),
    fun h h' => Subtype.ext ((nz h).1.trans (nz h').1.symm), fun x y => ?_⟩
  simp only [contract]; split <;> simp [sign, C.scalar_nonpos]

lemma Sparse.swap {C : Tariff K} {f : X → R → K} (h : Sparse C f) :
    Sparse C (fun x y => f y x) :=
  ⟨fun a b => h.col a b, fun a b => h.row a b, fun x y => h.bound y x⟩

open Real

lemma level_size [Nonempty (Level Q b)] : log (Nat.card (Level Q b)) ≤ Q := by
  calc
    _ ≤ log ((2 : ℝ) ^ Q) := by
      apply log_le_log (by exact_mod_cast Nat.card_pos)
      rw [Nat.card_eq_fintype_card, card_level]
      exact_mod_cast Nat.choose_le_two_pow Q b
    _ ≤ Q := by
      rw [log_pow]
      exact mul_le_of_le_one_right (by positivity) ((log_le_sub_one_of_pos (by norm_num)).trans
        (by norm_num))

public theorem cut (T : A × Y → K) {d c : ℝ}
    (h : |c| < d * log (Nat.card A)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × (R × R) → K),
      U + flipWire V = tmul T (wire R K) ∧
      log (Nat.card R) ≤ Nat.card A ∧ Cut C d c T U ∧ Cut C d (-c) T V := by
  classical
  rw [Nat.card_eq_fintype_card] at h
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level Q Fintype.card_pos h
  let R := Level Q (b+1)
  let U : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t s
  let V : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (create (b:=b) K (e i) * contract (b:=b) K (e j)) s t
  have hR : Nonempty (Level Q (b+1)) := nonempty_Level (by omega)
  refine ⟨R, inferInstance, hR, U, V, ?_, ?_, ?_, ?_⟩
  · funext ⟨⟨i,y⟩,s,t⟩
    dsimp [flipWire, U, V]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_eq_single i]
    · rw [← Matrix.add_apply, anticommutator]
      simp [Matrix.one_apply, wire, eq_comm]
    · intro j _ hj
      rw [← Matrix.add_apply, anticommutator]
      simp [Ne.symm hj]
    · simp
  · conv_rhs => rw [Nat.card_eq_fintype_card]
    exact level_size
  · have : Nonempty (Level Q (b+2)) := nonempty_Level hb
    refine diagram C (B := Level Q (b+2))
      (fun i s k => create K (e i) k s) (fun j t k => contract K (e j) t k)
      (fun _ => (sparse_create ..).swap) (fun _ => sparse_contract ..) h₁ ?_
    intro i y s t
    refine Finset.sum_congr rfl fun j _ => congrArg (T (j,y) * ·) ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · have : Nonempty (Level Q b) := nonempty_Level (by omega)
    exact diagram C (B := Level Q b)
      (fun i s k => create K (e i) s k) (fun j t k => contract K (e j) k t)
      (fun _ => sparse_create ..) (fun _ => (sparse_contract ..).swap) h₂ (fun _ _ _ _ => rfl)

end OAI.NumberTheory.BSD.C02.Rot.Couple
