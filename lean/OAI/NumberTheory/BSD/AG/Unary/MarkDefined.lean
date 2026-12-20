module
public import OAI.NumberTheory.BSD.AG.Unary.MarkLemma
public import OAI.NumberTheory.BSD.AG.Deck.Defined
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Field of definition in the unary comparison

`DefinedOrd` for unary sections is equivalent to Galois covariance.
As an application `splitσ` preserves field of definition.
-/

set_option autoImplicit false
-- Avoid expensive failed scalar restriction searches on MarkVal.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem

namespace OAI.NumberTheory.BSD.AG
open RankCircuits RankCircuits.EC ShaFiniteness

public section

class ToSDefinedAPI : Prop where
  definedOrd_iff_toS {F : Amb} (hF : F ≤ alg) {E : Geo} {i : Axis} {n : ℕ} {s}
    (hs : s ∈ sections E false (n • i.sq)) :
    DefinedOrd E (n • i.sq) F s ↔
      Covariant (fun g => (i.color.geo E).auto g) F (toS E i n s)

export ToSDefinedAPI (definedOrd_iff_toS)

variable [ToSDefinedAPI] {F : Amb} {E : Geo} {i : Axis} {n k : ℕ} {s : MarkVal}

theorem MatchS.defined_iff {f} (h : MatchS E i n s f) (hF : F ≤ alg) :
    DefinedOrd E (n • i.sq) F s ↔ Covariant (fun g => (i.color.geo E).auto g) F f := by
  rw [← h.eq]
  exact definedOrd_iff_toS hF h.mem

theorem _root_.OAI.NumberTheory.BSD.DefinedOrd.toS_cov
    (h : DefinedOrd E (n • i.sq) F s) :
    Covariant (fun g => (i.color.geo E).auto g) F (toS E i n s) :=
  (definedOrd_iff_toS h.le_alg h.mem).mp h

theorem _root_.OAI.NumberTheory.BSD.DefinedOrd.splitσ [ToSAPI]
    (h : DefinedOrd E ((n+k) • i.sq) F s) :
    DefinedOrd E (n • i.sq) F (splitσ E i n k s) := by
  rw [definedOrd_iff_toS h.le_alg (splitσ_mem ..), toS_splitσ]
  exact shortenS_covariant (toS_mem ..) h.toS_cov

end

/-! ## Proof -/

open stage

private theorem stage_toSF_incl (E : Geo) {F : Amb} (hF : F ≤ alg) (i : Axis)
    (r : Val (stage E F false {i})) :
    stage.toSF E Kalg i ((stage.incl E hF false {i}).val r) = stage.toSF E F i r := by
  funext P
  rw [toSF_apply, toSF_apply, Hom.val_apply]
  congr 1
  refine stage.ext_false rfl (fun j hj => ?_)
  obtain rfl := Finset.mem_singleton.mp hj
  change coord _ _ _ _ _ (axis _ Kalg _ _) = _
  rw [coord_axis, coord_axis]

public theorem toSDefinedAPI [ToSAPI] [DefinedOrdAPI] [GradeAPI] [Curve.ToSFAPI] :
    ToSDefinedAPI where
  definedOrd_iff_toS {F} hF {E i n s} hs := by
    have hw : RawWidth false (n • i.sq) := i.rawWidth.nsmul _
    have ho : RealMatrix (n • i.sq) ∨ Complex.I ∈ F := by
      left
      apply RealMatrix.nsmul
      intro a b
      rw [Axis.sq_apply]
      split <;> simp
    have hj : (n • i.sq).In {i} :=
      (FMat.In.sq (Finset.mem_singleton_self i)).smul _
    have pull : (uLine E F i n).pull (stage.incl E hF false {i}) =
        uLine E Kalg i n := by
      rw [uLine, uLine, Line.nsmul_pull, ← Line.pull_comp]
      rfl
    rw [DefinedOrd.iff_represents hw hF ho hj, line_axis_nsmul,
      stage.toSF_cov F (toS_mem ..)]
    change (uLine E F i n).Represents hF s ↔ _
    unfold Line.Represents
    rw [pull]
    refine exists_congr fun r => and_congr_right fun hr => ?_
    have hr' := hr.pull (stage.incl E hF false {i})
    rw [pull] at hr'
    rw [eq_comm, eq_encode_iff_toS hs hr', stage_toSF_incl, eq_comm]

end OAI.NumberTheory.BSD.AG
