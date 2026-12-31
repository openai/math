module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Outfit
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.YardSource
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Refund
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.FreightBill
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Lookout
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction

/-!
# Outfitting
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.Valid] [B.R.NeutralTensor]

private def scalar (h : B.P.scalarMotion.sample.OptimizerLaws) : Scalar B.R where
  Has := B.P.scalarMotion.sample.Core _
  clear hv hx := h.core_clear hv hx
  inf := h.core_inf
  sup := h.core_sup
  cyl hv hx := h.core_tLeft hx hv
  opt {V x y} hp hxy hx hy r := by
    simpa only [demand, CutTilt.charges_nil, add_zero] using
      h.core_topOpt ⟨hx,hy,hxy,hp.d,CutTilt.uses_nil _⟩ (-r)

lemma outfitting [HaveTiltTrick] [OptimizationAPI] [KernelAPI] [HaveTapeSource]
    [LimitsAPI] [DiagonalAPI] [Transverse.BaseStrongAPI]
    (h : ∀ B : Base, [B.Valid] →
      ∃ (t : Tape B.P (1/50)) (l : t.Label Unit), t.Full ∧ l.Phase B.P.scalarMotion) :
    Outfit where
  issued B _ _ := by
    obtain ⟨t,l,-,hl⟩ := h B
    have hu : ∀ p, p ∈ t.uses := fun p => hl.subset (Set.mem_univ p)
    have hp := hl.tape.places.mono (Set.univ_subset_iff.mpr
      (Set.eq_univ_of_forall hu))
    have h := hl.source_good
    have k := h.optimizerLaws
    let S := scalar k
    have yard : Yard S t := yardOfSource hl.tape hu hl.label
      h.toRankLaws h.sectionLaws.core_ker
    have := freight hp
    obtain ⟨_,ec⟩ := B.exists_ec
    have := refund ec
    have := spectators (Transverse.BaseStrongAPI.strong B).universal
    exact ⟨⟨S, k.toAction.D_mem, hp, yard.shipping hp⟩⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
