module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Index

/-!
# Small limits of an EC arithmetic
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Cardinal

variable {Λ : Cardinal.{0}} {I : Type}

private theorem infinite_bound (h : LargeCard Λ) : ℵ₀ ≤ Λ :=
  (aleph0_lt_continuum.trans h.cof_gt).le.trans (by simpa using Λ.ord.cof_le_card)

-- Same proof as `LargeCard.power_aleph0` in `HullAPI`.
open Set Function Saturation in
theorem LargeCard.power_eq [Nonempty I] (h : LargeCard Λ) (small : #I < Λ.ord.cof) :
    Λ ^ #I = Λ := by
  have inf := infinite_bound h
  rw [show Λ ^ #I = #(I → Idx Λ) by rw [← power_def, mk_idx]]
  refine le_antisymm ?_ ?_
  · let f : ((i : Idx Λ) × (I → Iio i)) → I → Idx Λ := fun p j => p.2 j
    have surj : Surjective f := by
      intro g
      obtain ⟨i, hi⟩ := idx_bound small g
      exact ⟨⟨i, fun j => ⟨_, hi j⟩⟩, rfl⟩
    refine (mk_le_of_surjective surj).trans ?_
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => Λ) ?_).trans ?_
    · intro i
      rw [← power_def]
      refine (power_le_power_right (cantor _).le).trans ?_
      rw [← power_mul]
      have smaller : #I < Λ := small.trans_le (by simpa using Λ.ord.cof_le_card)
      exact (h.strongLimit.isStrongPrelimit (mul_lt_of_lt inf
        (by simpa [Idx] using mk_Iio_lt i) smaller)).le
    · rw [sum_const, lift_id, lift_id, mk_idx, mul_eq_self inf]
  · exact (mk_idx Λ).ge.trans (mk_le_of_injective (f := fun i _ => i)
      (fun _ _ h => congrFun h (Classical.arbitrary I)))

theorem SizeProfile.largeCard {R : I → Arith} {S : Arith} [Nonempty I]
    (profile : SizeProfile R S) (h : LargeCard Λ)
    (small : #I < Λ.ord.cof) (size : ∀ i, (R i).SizeLE Λ) :
    S.SizeLE Λ :=
  h.power_eq small ▸ profile Λ (infinite_bound h) size

theorem EC.smallLimit [LimitsAPI] [DiagonalAPI] {R : Arith}
    (ec : EC R Λ) (U : UFrame I) [U.CI] (small : #I < Λ.ord.cof) :
    ∃ (T L : Arith) (s : Map T L) (a : ALim U (fun _ => R) s) (f : Map R T),
      Full T ∧ Trimmed T ∧ T.SizeLE Λ ∧ Nonempty (Diagonal a.pass f) ∧
      Nonempty (ReturnFilter f Λ.ord.cof) := by
  have := U.nonempty
  have := ec.full
  have := ec.trimmed
  obtain ⟨T,L,s,a,h,k,_,_,prof,_⟩ := LimitsAPI.trim U (fun _ => R)
  obtain ⟨f,d⟩ := DiagonalAPI.diag a.pass
  have size := prof.largeCard ec.large small (fun _ => ec.size)
  exact ⟨T,L,s,a,f,h,k,size,d,ec.returns f d.some.strong k size⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
