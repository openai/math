module

public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.Base.Returning
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Along
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Index

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith Cardinal

variable {I : Type}

/-- An arithmetic ultrapower with marked diagonal and a large return
filter. This data is useful when not just one home passage is needed,
but one whose diagonal action fixes prescribed data. -/
structure Refuge (B : Base) (U : UFrame I) (κ : Cardinal.{0}) where
  C : Base
  full : C.R.Full
  trimmed : C.R.Trimmed
  big : 𝔠 < κ
  L : Arith
  embed : Map C.R L
  lim : ALim U (fun _ => B.R) embed
  m : Map B.R C.R
  diag : Diagonal lim.pass m
  preserves : B.Preserves C m
  ret : ReturnFilter m κ

namespace Refuge

variable {B : Base} {U : UFrame I} {κ} (d : Refuge B U κ)

/-- Relay to the refuge, `p` defeq `lim.pass`. -/
def relay : Relay U (fun _ => B) d.C :=
  d.preserves.toRelay d.diag

open Filter

theorem eventually :
    ∀ᶠ r in d.ret.l, d.C.Preserves B r.toMap :=
  d.preserves.returning d.ret d.big

theorem eventually_home [B.R.Coherent] :
    ∀ᶠ r in d.ret.l, ∃ q : Home B U, q.p.T.IsDense ∧
      Nonempty (Diagonal q.p (d.m.seq r.toMap)) := by
  have := d.full
  filter_upwards [d.eventually] with r hr
  let g := d.diag.passAlong r.toMap r.strong (reg_of_coherent B.R)
  exact ⟨(d.preserves.seq hr).toRelay g, (inferInstance : IsDense d.C.R), ⟨g⟩⟩

end Refuge

class HaveRefuge : Prop where
  of_ec (B : Base) {Λ} (h : B.R.EC Λ)
    {I : Type} (U : UFrame I) [U.CI] (small : #I ≤ 𝔠) :
    Nonempty (Refuge B U Λ.ord.cof)

theorem exists_refuge [HaveRefuge] (B : Base) [B.Valid]
    (U : UFrame I) [U.CI] (small : #I ≤ 𝔠) :
    ∃ κ, Nonempty (Refuge B U κ) :=
  ⟨_,HaveRefuge.of_ec B B.exists_ec.choose_spec U small⟩

private theorem dense [HaveRefuge] (B : Base) {Λ} (h : B.R.EC Λ) (U : UFrame I) [U.CI]
    (small : #I ≤ 𝔠) : ∃ q : Home B U, q.p.T.IsDense := by
  have := h.full
  obtain ⟨d⟩ := HaveRefuge.of_ec B h U small
  obtain ⟨_,q,hq,-⟩ := d.eventually_home.exists
  exact ⟨q,hq⟩

theorem HaveRefuge.home [HaveRefuge] : HaveHome where
  of_ec B _ h _ U _ small := (dense B h U small).nonempty
  dense_of_ec B _ h _ U _ small := dense B h U small

variable {κ : Cardinal.{0}}

-- As in LargeCard.power_aleph0
open Set Function Saturation in
private theorem small_power [Nonempty I] (h : LargeCard κ) (a : #I ≤ 𝔠) :
    κ ^ #I = κ := by
  rw [show κ ^ #I = #(I → Idx κ) by rw [← power_def, mk_idx]]
  refine le_antisymm ?_ ?_
  · have kinf := (aleph0_lt_continuum.trans h.continuum_lt).le
    let f : ((i : Idx κ) × (I → Iio i)) → I → Idx κ := fun p j => p.2 j
    have surj : Surjective f := by
      intro g
      obtain ⟨i, hi⟩ := idx_bound (a.trans_lt h.cof_gt) g
      exact ⟨⟨i, fun j => ⟨_, hi j⟩⟩, rfl⟩
    refine (mk_le_of_surjective surj).trans ?_
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => κ) ?_).trans ?_
    · intro i
      rw [← power_def]
      refine (power_le_power_right (cantor _).le).trans ?_
      rw [← power_mul]
      exact (h.strongLimit.isStrongPrelimit (mul_lt_of_lt kinf
        (by simpa [Idx] using mk_Iio_lt i) (a.trans_lt h.continuum_lt))).le
    · rw [sum_const, lift_id, lift_id, mk_idx, mul_eq_self kinf]
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact (mk_idx κ).ge.trans (mk_le_of_injective (f := fun i _ => i)
      (fun _ _ h => congrFun h i))


theorem HaveRefuge.of_limits [LimitsAPI] [DiagonalAPI] : HaveRefuge where
  of_ec B κ h I U _ small := by
    have := h.full
    have := h.trimmed
    obtain ⟨_,_,_,l,f,t,_,_,size,_⟩ := LimitsAPI.trim U (fun _ => B.R)
    obtain ⟨m,⟨d⟩⟩ := DiagonalAPI.diag l.pass
    have := U.nonempty
    have s := size κ (aleph0_lt_continuum.trans h.large.continuum_lt).le (fun _ => h.size)
    rw [small_power h.large small] at s
    obtain ⟨F⟩ := h.returns m d.strong t s
    exact ⟨B.push m,f,t,h.large.cof_gt,_,_,l,m,d,B.preserves_push m,F⟩

end OAI.NumberTheory.Langlands.Base
