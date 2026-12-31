module

public import Mathlib.Algebra.Group.Action.Sum
public import OAI.NumberTheory.Langlands.FRep.Defs
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Permutation representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

universe u

variable (k : Type) (G : Type u) (I J : Type) [Field k] [Group G]
variable [Finite I] [Finite J] [MulAction G I] [MulAction G J]

/-- Permutation representation on an action set. -/
@[instance_reducible]
def perm : FRep k G := of (W := I → k) {
  toFun g := {
    toFun x i := x (g⁻¹ • i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]
}

theorem perm_apply (g : G) (x : I → k) (i : I) :
    (perm k G I).ρ g x i = x (g⁻¹ • i) := rfl

@[simp] theorem dim_perm : (perm k G I).dim = Nat.card I := by
  cases nonempty_fintype I
  simp [dim, perm, Nat.card_eq_fintype_card]

theorem perm_sum : (perm k G (I ⊕ J)).Iso ((perm k G I).prod (perm k G J)) :=
  ⟨Equiv.mkOf _ _ (LinearEquiv.sumArrowLequivProdArrow ..) (fun _ _ => rfl)⟩

theorem perm_unique [Unique I] : (perm k G I).Iso 1 := by
  refine ⟨Equiv.mkOf _ _ (LinearEquiv.piUnique _ (fun _ => k)) ?_⟩
  exact fun g x => congrArg x (Subsingleton.elim (g⁻¹ • default) default)

@[simp] theorem char_perm_sum : (perm k G (I ⊕ J)).char = (perm k G I).char + (perm k G J).char := by
  rw [(perm_sum ..).char, char_prod]

theorem char_perm (g : G) :
    (perm k G I).char g = Nat.card {i : I // g • i = i} := by
  classical
  cases nonempty_fintype I
  have e (i : I) : g⁻¹ • i = i ↔ g • i = i := by rw [inv_smul_eq_iff, eq_comm]
  change LinearMap.trace k (I → k) _ = _
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k I)]
  simp [Matrix.trace, perm, of, Pi.single_apply,
    e, Nat.card_eq_fintype_card, Fintype.card_subtype]

@[simp] theorem char_perm_prod :
    (perm k G (I × J)).char = (perm k G I).char * (perm k G J).char := by
  ext g
  simp only [char_perm, Pi.mul_apply, ← Nat.cast_mul, ← Nat.card_prod]
  refine congrArg _ (Nat.card_congr ?_)
  exact (Equiv.subtypeEquivRight (fun _ => Prod.ext_iff)).trans
    (Equiv.subtypeProdEquivProd (p := fun i => g • i = i) (q := fun i => g • i = i))

