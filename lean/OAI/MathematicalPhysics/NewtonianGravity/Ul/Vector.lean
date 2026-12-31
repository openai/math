module

public import OAI.MathematicalPhysics.NewtonianGravity.Ul.Transfer
public import OAI.MathematicalPhysics.NewtonianGravity.AngularDefs

/-!
# Basic ultrapower vector operations

Lift real inner products and exterior product. For lemmas not explicit here,
`transfer` is convenient.
-/

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Ul

variable [World] {E : Type*} {d : ℕ}

/-- Real inner product on ultravectors. -/
@[ultra] def inn [Inner ℝ E] (x y : Ul E) : Ul ℝ := std (inner ℝ) x y

/-- Exterior product on ultravectors. -/
@[ultra] def uwedge (x y : Ul (V d)) : Ul (Biv d) :=
  std (fun a b => wedge a b) x y

lemma un_std [Norm E] (x : E) : un (std x) = std ‖x‖ := by
  transfer
  rfl

lemma un_real (x : Ul ℝ) : un x = |x| := by
  transfer
  exact Real.norm_eq_abs _

section Prod
variable {F : Type*} [Norm E] [Norm F]

lemma un_prod (x : Ul (E × F)) : un x = max (un x.fst) (un x.snd) := by
  transfer
  exact Prod.norm_def _

lemma un_pair (x : Ul E) (y : Ul F) : un (pair x y) = max (un x) (un y) := by
  rw [un_prod, fst_pair, snd_pair]

end Prod

lemma un_smul [Norm E] [SMul ℝ E] [NormSMulClass ℝ E] (c : Ul ℝ) (x : Ul E) :
    un (c • x) = |c| * un x := by
  transfer
  exact norm_smul ..

lemma un_add_le [SeminormedAddGroup E] (x y : Ul E) : un (x + y) ≤ un x + un y := by
  transfer
  exact norm_add_le ..

lemma un_sub_le [SeminormedAddGroup E] (x y : Ul E) : un (x - y) ≤ un x + un y := by
  transfer
  exact norm_sub_le ..

lemma un_nonneg [SeminormedAddGroup E] (x : Ul E) : 0 ≤ un x := by
  transfer
  exact norm_nonneg _

lemma un_zero [SeminormedAddGroup E] : un (0 : Ul E) = 0 := by
  transfer
  exact norm_zero

lemma un_neg [SeminormedAddGroup E] (x : Ul E) : un (-x) = un x := by
  transfer
  exact norm_neg _

lemma un_abs_sub_le [SeminormedAddCommGroup E] (x y : Ul E) :
    |un x - un y| ≤ un (x - y) := by
  transfer
  exact abs_norm_sub_norm_le ..

lemma un_pos_iff [NormedAddGroup E] {x : Ul E} : 0 < un x ↔ x ≠ 0 := by
  transfer
  exact norm_pos_iff

lemma un_eq_zero [NormedAddGroup E] {x : Ul E} : un x = 0 ↔ x = 0 := by
  transfer
  exact norm_eq_zero

section Inner
variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma inn_abs_le (x y : Ul E) : |inn x y| ≤ un x * un y := by
  transfer
  exact abs_real_inner_le_norm ..

lemma inn_self (x : Ul E) : inn x x = un x ^ 2 := by
  transfer
  exact real_inner_self_eq_norm_sq _

lemma inn_comm (x y : Ul E) : inn x y = inn y x := by
  transfer
  exact real_inner_comm ..

end Inner

lemma un_uwedge_le (x y : Ul (V d)) : un (uwedge x y) ≤ un x * un y := by
  transfer
  exact norm_wedge_le ..

lemma un_uwedge_sq (x y : Ul (V d)) :
    un (uwedge x y) ^ 2 = un x ^ 2 * un y ^ 2 - inn x y ^ 2 := by
  transfer
  exact norm_wedge_sq ..

lemma uwedge_self (x : Ul (V d)) : uwedge x x = 0 := by
  transfer
  exact wedge_self _

lemma uwedge_swap (x y : Ul (V d)) : uwedge x y = -uwedge y x := by
  transfer
  exact wedge_swap ..

end OAI.MathematicalPhysics.NewtonianGravity.Ul
