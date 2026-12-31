module

public import OAI.NumberTheory.Langlands.AG.TubeClosure.TubeLift
import OAI.NumberTheory.Langlands.AG.UniversalRadicial
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Smooth

/-! The pqp radicial isomorphism criterion. -/

open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.AG.TubeClosure

open Langlands
open Space
variable {k : Type} [Field k] [ChartedAPI k] {X Y Z : Space k}

private lemma scheme (hx : PerfectQP X) (hy : PerfectQP Y)
    {f : X ⟶ Y} (hf : PQPProper f) (hs : Surjective (ptMap f)) (hr : FieldMono f) :
    IsIso f := by
  have := hx.qcSepScheme
  have := hy.qcSepScheme
  have ⟨p,hp,c,r,_⟩ := hx
  have := hx.charted.isPerfect p
  have := hy.charted.isPerfect p
  exact (hf.universallyClosed.closedImm p (representable f) hr).isIso_of_reduced
    hy.charted.reduced hs

public theorem criterion : Criterion k := by
  intro Y X f hy hx hf hs hi
  have hr : FieldMono f := by
    intro K i
    let := i.toField
    exact hi K
  have := hx.fpqcSheaf
  have := hy.fpqcSheaf
  obtain ⟨U,g,c,s⟩ := hy.atlas
  have e := etale_iff.mp c.etale
  have t : FpqcJoint (fun _ : Unit => g) :=
    .of_flat_lfp (fun _ => e.1) (fun _ => e.2.2) (fun x => ⟨(),s x⟩)
  refine FpqcLocal.of_joint IsIso (relFpqc f) t fun _ => ?_
  have sq := pb.isPullback f g
  refine scheme (hf.rep sq c.domain) c.domain (hf.base sq) ?_ (hr.pb_snd g)
  rw [← Set.range_eq_univ, sq.flip.range_ptMap, hs.range_eq]; rfl

end OAI.NumberTheory.Langlands.AG.TubeClosure
