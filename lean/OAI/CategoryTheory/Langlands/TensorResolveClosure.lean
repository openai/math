module

public import OAI.CategoryTheory.Langlands.TensorResolveAPI.ResolveAPI
import OAI.CategoryTheory.Langlands.TensorTransfer.TransferSeed
import OAI.NumberTheory.Langlands.AF.Resolves.Bi
import OAI.NumberTheory.Langlands.AF.Resolves.Naturals
import OAI.CategoryTheory.Langlands.TensorTransfer.ProbePromote

/-!
# Extension of tensor structures and functors along resolutions

The tensor product extends in each variable, transformations likewise by
right exactness, coherence by transfer through generating epimorphisms.
-/

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac
open TensorTransfer

public theorem tensorResolveAPI : TensorResolveAPI where
  tensor := by
    intro C D _ _ i hi left right
    obtain ⟨m, mr, ml, ⟨a⟩⟩ := hi.lift_bi hi ((tensorBi C).post i) right left
    have f := hi.naturals D
    have k : (AF.id D).RightExact := by intro _ _ _ _ _ u v; exact ⟨u, v⟩
    have hd : Nonempty (Draft a) := by
      refine exists_draft a ((assocSeed a).lift f f f ?_ ?_) (lift₂ f _ ml mr mr ml)
        (f.lift_iso (ml _) k _) (f.lift_iso (mr _) k _)
      · exact graft_sections AF.RightExact.seq ml mr ml mr
      · obtain ⟨p, q, r⟩ := graft_sections AF.RightExact.seq ml mr (n := m.flip) mr ml
        exact ⟨r, p, q⟩
    obtain ⟨d⟩ := hd
    have h : BiStrong False m := ⟨fun _ => strong' (ml _), fun _ => strong' (mr _)⟩
    let := d.tensor h (dense' hi.cover)
    exact ⟨inferInstance, ⟨ml, mr⟩, ⟨d.monoidal h _⟩⟩
  promote := by
    intro C D E _ _ _ _ _ _ _ i hi F G hG e
    refine TensorTransfer.promote i F e (hi.naturals E) ?_
      (fun _ => hG.seq (tLeft_rightExact _)) (fun _ => hG.seq (tRight_rightExact _))
      (fun _ => (tLeft_rightExact _).seq hG) (fun _ => (tRight_rightExact _).seq hG)
    intro X
    obtain ⟨x, p, hp⟩ := hi.cover X
    exact ⟨x, p, hG.map_epic hp⟩

end OAI.CategoryTheory.Langlands
