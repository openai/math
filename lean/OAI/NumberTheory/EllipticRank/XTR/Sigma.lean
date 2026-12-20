module
public import OAI.NumberTheory.EllipticRank.XTR.Output

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

namespace Sigma

variable {I : Obj.{0}}

theorem nn (v w : Temp I) : 0 ≤ sigma v w := by standardize; positivity

variable [HFinite I]

theorem bound (v w : Temp I) :
    sigma v w = 0 ∨ ∃ i, (sigma v w)^2 ≤ hlog 2 * (hcard I * (v i - w i)^2) := by
  have fin : HFinite I := inferInstance
  standardize with fin
  let := Fintype.ofFinite I
  simp only [tsum_fintype,Nat.card_eq_fintype_card]
  cases isEmpty_or_nonempty I
  · simp
  right
  obtain ⟨i,k⟩ := Finite.exists_max (fun i => (v i - w i)^2)
  use i
  rw [Real.sq_sqrt (by positivity)]
  gcongr
  · simp
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => k j)

theorem mild {v w : Temp I} {A : Scale} (card : A.Mod (hcard I))
    (mv : ∀ i, A.Mod (v i)) (mw : ∀ i, A.Mod (w i)) :
    A.Mod (sigma v w) := by
  rcases bound v w with h | ⟨i,h⟩
  · trop
  · trop [mv i,mw i,hlog_two]

theorem lip_sq (v w v' w' : Temp I) :
    sigma v w = sigma v' w' ∨ ∃ i,
    |sigma v w^2 - sigma v' w'^2| ≤
      hlog 2 * (hcard I * |(v i - w i)^2 - (v' i - w' i)^2|) := by
  have fin : HFinite I := inferInstance
  standardize with fin
  let := Fintype.ofFinite I
  simp only [tsum_fintype,Nat.card_eq_fintype_card]
  cases isEmpty_or_nonempty I
  · simp
  right
  obtain ⟨i,k⟩ := Finite.exists_max (fun i => |(v i - w i)^2 - (v' i - w' i)^2|)
  use i
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    ←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ Real.log 2 from Real.log_nonneg (by norm_num)),← Finset.sum_sub_distrib]
  gcongr
  · simp
  apply (Finset.abs_sum_le_sum_abs ..).trans
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => k j)

/-- Gaussian SD through scale unchanged by component perturbations. -/
theorem stable {v w v' w' : Temp I} {A : Scale} (card : A.Mod (hcard I))
    (mv : ∀ i, A.Mod (v i)) (mw : ∀ i, A.Mod (w i))
    (ev : ∀ i, v i =ₐ[A.v] v' i) (ew : ∀ i, w i =ₐ[A.v] w' i) :
    sigma v w =ₐ[A.v] sigma v' w' := by
  rcases lip_sq v w v' w' with h | ⟨i,h⟩
  · trop
  · rw [sq_sub_sq,sq_sub_sq] at h
    trop +ring [mv i,mw i,ev i,ew i,hlog_two,nn v w,nn v' w']

end Sigma
end OAI.NumberTheory.RankCircuits.XTR
