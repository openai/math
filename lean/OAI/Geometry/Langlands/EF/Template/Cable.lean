module

public import OAI.Geometry.Langlands.EF.Template.Cover
public import OAI.NumberTheory.Langlands.Tensor.Law
import OAI.NumberTheory.Langlands.Tensor.Diag
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-!
# Pricing cables
-/

namespace OAI.Geometry.Langlands.EF.Template

open NumberTheory.Langlands.Tensor

variable {V E : Type} {p : Price V ℚ}

open Classical in
public theorem price_pair (hp : p.Law .trivial) (f : Bool → V)
    (A : Type) [Finite A] [Nonempty A] [DecidableEq A] :
    p.eval (.pi (fun b => .single (f b)))
      (fun a : Bool → A => if a false = a true then 1 else 0) =
        ↑(p.gap .trivial (f false) (f true) * Real.log (Nat.card A)) := by
  have h := hp.diag_one {f false, f true} (by simp) A
  rw [← p.gap_def, Tariff.side_trivial, add_zero] at h
  rw [← h]
  refine (p.eval_pad (fun a _ => a) ?_ ?_ ?_).symm
  · simp [or_imp]
  · simp
  · intro a ha
    rw [ite_eq_right]
    exact fun e => ha ⟨a false, funext fun | false => rfl | true => e⟩

public theorem price_cable [Finite E] (hp : p.Law .trivial)
    (f : E → Bool → V) (x : E → ℕ) :
    p (cable f x) = ↑(length f x (p.gap .trivial) * Real.log 2) := by
  classical
  let := Fintype.ofFinite E
  let t (e) (a : Bool → Fin (x e) → Bool) : ℚ := if a false = a true then 1 else 0
  have tprod : (fun z : Pegs x => (wireId z : ℚ)) = tpi t := by
    funext z
    simp only [wireId, tpi, finprod_eq_prod_of_fintype]
    split
    · rename_i h
      simp [t, h]
    · rename_i h
      obtain ⟨e, he⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [t, he])]
      norm_num
  change p.eval (pegsFormat f x) (fun z => (wireId z : ℚ)) = _
  rw [pegsFormat, tprod, hp.pi, length, finsum_eq_sum_of_fintype,
    Finset.sum_mul, WithBot.coe_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := price_pair hp (f e) (Fin (x e) → Bool)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow, ← mul_assoc, mul_comm _ (x e : ℝ)] at h
  exact h

end OAI.Geometry.Langlands.EF.Template
