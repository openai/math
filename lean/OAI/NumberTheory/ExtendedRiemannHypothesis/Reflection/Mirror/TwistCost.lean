module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistForm
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistTagPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Routing
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# Twist cost at finite lanes

`cost p π` on a nonzero two-page tensor: price after twisting by the
given list `π`, net of an independent diagonal on the controls with
dimension equal to the list length. Here we prove the key inequalities
for `t:twist`:

* list comparison and subadditivity (both from the single argument
  `cost_pair` grouping by relative permutation);
* superadditivity in lane count.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K N I : Type} [Field K] {S : Finset Plane} [Fintype N] [Finite I]
variable (p : Price K Plane) (π : I → Perm N)

/-- Cost of list twist, net of independent permutation label.
At zero we set this to zero. -/
def cost (x : Obj K (Pages S)) : ℝ :=
  if x = 0 then 0 else p (twist π (Quotient.out x)) - wid p S * bits I

lemma cost_zero : cost p π (0 : Obj K (Pages S)) = 0 := ite_eq_left rfl

variable [Nonempty ↥S]

lemma cost_eq {U : Raw K (Pages S)} (h : U.obj ≠ 0) :
    cost p π U.obj = p (twist π U) - wid p S * bits I := by
  have hout : (Quotient.out U.obj).obj = U.obj := Quotient.out_eq _
  have he : p (twist π (Quotient.out U.obj)) = p (twist π U) :=
    le_antisymm (p.res (twist_res π (by rw [hout]))) (p.res (twist_res π (by rw [hout])))
  rw [cost, ite_eq_right h, he]

variable [Nonempty I]

lemma cost_one : cost p π (1 : Obj K (Pages S)) = 0 := by
  rw [← Raw.one_obj, cost_eq p π one_ne_zero, twist_one, p.label]
  exact sub_self _

omit [Nonempty I] in
private lemma res_ne {x y : Obj K (Pages S)} (h : x.Res y) (hy : y ≠ 0) :
    cost p π y ≤ cost p π x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  rw [cost_eq p π hy, cost_eq p π (h.ne hy)]
  gcongr
  exact p.res (twist_res π h)

lemma cost_nonneg (x : Obj K (Pages S)) : 0 ≤ cost p π x := by
  obtain rfl | hx := eq_or_ne x 0
  · exact (cost_zero p π).ge
  · simpa only [cost_one] using res_ne p π (Obj.Res.one hx) one_ne_zero

lemma cost_res {x y : Obj K (Pages S)} (h : x.Res y) : cost p π y ≤ cost p π x := by
  obtain rfl | hy := eq_or_ne y 0
  · exact (cost_zero p π).le.trans (cost_nonneg p π x)
  · exact res_ne p π h hy

lemma cost_factor {x : Obj K (Pages S)} {y} (hx : x ≠ 0) (hy : y ≠ 0)
    {f} (hf : f = page1 S ∨ f = page2 S) :
    cost p π (x * Obj.map f y) = cost p π x + Fintype.card N * p y := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  have h : (U.prod (V.map f)).obj ≠ 0 := by simpa using And.intro hx hy
  have eq : twist π (U.prod (V.map f)) = twist π U * V.obj ^ Fintype.card N := by
    rcases hf with rfl | rfl
    · exact twist_factor1 π U V
    · exact twist_factor2 π U V
  rw [← Raw.map_obj, ← Raw.prod_obj, cost_eq p π h, eq,
    p.mul (twist_ne π hx) (pow_ne_zero _ hy), p.pow, cost_eq p π hx]
  ring

lemma cost_bound (x : Obj K (Pages S)) :
    ∃ C : ℝ, ∀ (N : Type) [Fintype N], cost p (full N) x ≤ Fintype.card N * C := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp [cost_zero]⟩
  obtain ⟨y, z, h⟩ := supply_pages x
  obtain ⟨hy, hz⟩ := mul_ne_zero_iff.mp (h.ne hx)
  refine ⟨p y + p z, ?_⟩
  intro M _
  have a := cost_factor (S := S) (y := y) p (full M) one_ne_zero (by simpa using hy) (.inl rfl)
  rw [one_mul, cost_one, zero_add] at a
  apply (cost_res p _ h).trans
  rw [cost_factor _ _ hy (by simpa using hz) (.inr rfl), a, mul_add]

section LaneChange

variable {M : Type} [Fintype M]

lemma cost_congr (x : Obj K (Pages S)) (e : N ≃ M) :
    cost p (full N) x = cost p (full M) x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  by_cases hx : U.obj = 0
  · rw [hx, cost_zero, cost_zero]
  rw [cost_eq _ _ hx, cost_eq _ _ hx, twist_congr U e,
    bits, bits, Nat.card_congr e.permCongr]

lemma cost_blocks (x : Obj K (Pages S)) :
    cost p (blocks N M) x = cost p (full N) x + cost p (full M) x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  by_cases hx : U.obj = 0
  · simp [hx, cost_zero]
  simp only [cost_eq _ _ hx, twist_blocks]
  rw [p.mul (twist_ne _ hx) (twist_ne _ hx), bits_prod]
  ring

end LaneChange

variable [PriceCorrespondence] (copy : CopyLaw)
include copy

/-- Subadditivity with possibly shorter list (or repetitions) in the first factor.
Groups of pairs with the same relative permutation are isomorphic to the list twist
of the product. Apply the price lower bound on such a tagged family. -/
lemma cost_pair (x y : Obj K (Pages S)) :
    cost p π (x * y) ≤ cost p π x + cost p (full N) y := by
  obtain rfl | hx := eq_or_ne x 0
  · simpa [cost_zero] using cost_nonneg p (full N) y
  obtain rfl | hy := eq_or_ne y 0
  · simpa [cost_zero] using cost_nonneg p π x
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  obtain ⟨X, _, L, t, htag, ht⟩ := twist_pair π U V
  have hn : (U.prod V).obj ≠ 0 := mul_ne_zero hx hy
  have h : wid p S * bits (Perm N) + p (twist π (U.prod V)) ≤
      p (twist π U) + p (twist (full N) V) := by
    apply le_trans _ (p.mul_le _ _)
    rw [htag]
    exact tag_lower copy p _ _ _ _
      (fun σ => by rw [ht]; exact twist_ne π hn) (fun σ => congrArg _ (ht σ))
  rw [← Raw.prod_obj, cost_eq _ _ hn, cost_eq _ _ hx, cost_eq _ _ hy]
  linarith only [h]

lemma cost_list_le (x : Obj K (Pages S)) :
    cost p π x ≤ cost p (full N) x := by
  simpa only [one_mul, cost_one, zero_add] using cost_pair p π copy 1 x

lemma cost_add (x : Obj K (Pages S)) (m n : ℕ) :
    cost p (full (Fin m)) x + cost p (full (Fin n)) x ≤ cost p (full (Fin (m + n))) x := by
  rw [← cost_blocks, ← cost_congr p x finSumFinEquiv]
  exact cost_list_le p _ copy x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
