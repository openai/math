module

public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Coefficient span from generic derivative rank

From formal derivative rank ≤r, positive Taylor coefficient matrices
through order d have columns spanned by ≤rd such columns. As in
`mixed:rank` use pivoting in the valuation ring to get integral
coefficients, then expand to order d in the local variable.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Mero

open Submodule Finset

variable {ι κ : Type} {R : Type} [CommRing R] {r : ℕ}

/-- Any r+1 columns linearly dependent. -/
def Dep (r : ℕ) (A : Matrix ι κ R) : Prop :=
  ∀ s : Fin (r+1) → κ, ∃ c : Fin (r+1) → R, (∃ j, c j ≠ 0) ∧
    ∀ i, ∑ j, c j * A i (s j) = 0

private theorem pivot [IsDomain R] [ValuationRing R]
    {A : Matrix ι κ R} (h : Dep r A) (s : Fin (r+1) → κ) :
    ∃ (p : Fin (r+1)) (d : Fin (r+1) → R),
      (fun i => A i (s p)) =
        -(∑ j ∈ univ.erase p, d j • (fun i => A i (s j))) := by
  obtain ⟨c,⟨k,hk⟩,hc⟩ := h s
  obtain ⟨p,-,hp⟩ := (univ : Finset (Fin (r+1))).exists_minimalFor
    (fun j => Associates.mk (c j)) univ_nonempty
  simp only [mem_univ,true_implies,Associates.mk_le_mk_iff_dvd] at hp
  choose d hd using fun j => (ValuationRing.dvd_total (c p) (c j)).elim id (hp ·)
  have ne : c p ≠ 0 := left_ne_zero_of_mul (hd k ▸ hk)
  refine ⟨p, d, ?_⟩
  ext i
  apply mul_left_cancel₀ ne
  simp only [Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_neg,mul_sum,
    ← mul_assoc,← hd,eq_neg_iff_add_eq_zero]
  rw [add_comm,sum_erase_add _ _ (mem_univ _),hc]

private theorem generators [Finite κ] [IsDomain R] [ValuationRing R]
    {A : Matrix ι κ R} (h : Dep r A) :
    ∃ S : Finset κ, S.card ≤ r ∧ ∀ j, (fun i => A i j) ∈
      span R (Set.range fun k : S => fun i => A i k) := by
  classical
  cases nonempty_fintype κ
  let v j i := A i j
  let U (S : Finset κ) := span R (Set.range fun j : S => v j)
  have mem {S : Finset κ} {j} (hj : j ∈ S) : v j ∈ U S :=
    subset_span ⟨⟨j,hj⟩,rfl⟩
  obtain ⟨S,hS,hmin⟩ := ({S : Finset κ | ∀ j, v j ∈ U S} : Finset _).exists_min_image
    card ⟨univ,mem_filter.mpr ⟨mem_univ _,fun _ => mem (mem_univ _)⟩⟩
  simp only [mem_filter,mem_univ,true_and] at hS hmin
  refine ⟨S,?_,hS⟩
  by_contra! gt
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (r+1)) (β := S)
    (by simpa)
  obtain ⟨p,d,he⟩ := pivot h (fun j => s j)
  have sub : U S ≤ U (S.erase (s p)) := by
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    change v k ∈ U _
    have aux (j : S) (hne : j ≠ s p) := mem (mem_erase.mpr ⟨mt Subtype.ext hne,j.prop⟩)
    by_cases ne : k = s p
    · rw [ne,show v (s p) = _ from he]
      exact neg_mem <| sum_mem fun j hj => smul_mem _ _ (aux _ (s.injective.ne (mem_erase.mp hj).1))
    exact aux k ne
  exact (card_erase_lt_of_mem (s p).prop).not_ge (hmin _ fun j => sub (hS j))

variable {K : Type} [Field K]

/-- Formal derivative given Taylor coefficients. -/
def diff (f : ι → κ → ℕ → K) : Matrix ι κ (PowerSeries K) :=
  .of fun i j => PowerSeries.mk fun k => (k+1 : K) * f i j (k+1)

/-- Column-span criterion, here with zero padding to a prescribed width. -/
theorem coeffSpan [Finite κ] [CharZero K] {f : ι → κ → ℕ → K} (h : Dep r (diff f))
    {d m : ℕ} (hm : r*d ≤ m) :
    ∃ v : Fin m → ι → K,
      (∀ k i, v k i = 0 ∨ ∃ j n, v k i = f i j n) ∧
      ∀ j n, n < d → (fun i => f i j (n+1)) ∈ span K (Set.range v) := by
  obtain ⟨S,hS,gen⟩ := generators h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := S × Fin d) (β := Fin m) (by simpa using (Nat.mul_le_mul_right d hS).trans hm)
  let v := Function.extend e (fun q i => f i q.1 (q.2+1)) (fun _ _ => 0)
  refine ⟨v,?_,fun j n hn => ?_⟩
  · intro k i
    unfold v Function.extend
    split
    · exact Or.inr ⟨_,_,rfl⟩
    · exact Or.inl rfl
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun _).mp (gen j)
  have eq :
      (n+1 : K) • (fun i => f i j (n+1)) =
        ∑ s, ∑ q ∈ antidiagonal n,
          (PowerSeries.coeff q.1 (c s) * (q.2+1 : K)) • (fun i => f i s (q.2+1)) := by
    funext i
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,PowerSeries.coeff_mul,
      diff,Matrix.of_apply,PowerSeries.coeff_mk,mul_assoc]
      using congrArg (PowerSeries.coeff n) (congrFun hc.symm i)
  rw [← Submodule.smul_mem_iff _ (show (n+1 : K) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n),eq]
  exact sum_mem fun s _ => sum_mem fun q hq => smul_mem _ _ <| subset_span
    ⟨e (s,⟨q.2,by rw [mem_antidiagonal] at hq; omega⟩),e.injective.extend_apply ..⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Mero
