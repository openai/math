module

public import OAI.NumberTheory.Langlands.DG.DGSeq
public import OAI.NumberTheory.Langlands.DG.FullStable
import OAI.NumberTheory.Langlands.DG.SeqTri
import OAI.NumberTheory.Langlands.StableFF

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Gloss

open CategoryTheory Limits

variable (D : DGCat) [Stable D]

private theorem apex (K : Shape) (p : Diag K D → Prop)
    (s : (K ⤇ D).triCat.Stable p)
    (i : K.Obj)
    (ff : ∀ x y, p x → p y → Function.Bijective (fun f : x ⟶ y => atV f i))
    (obj : ∀ u, ∃ x, p x ∧ x.ob i = u) :
    ((vert D i).comp ((K ⤇ D).ι p)).QEquiv := by
  let F := vert D i
  refine ⟨fun x y => ?_, ⟨fun u => ?_⟩⟩
  · change F.QPair x.1 y.1
    refine (F.qpair_iff_r ..).mpr fun n t => ff x.1 t.obj x.2 ?_
    exact (t.stable_iff s).mpr y.2
  · obtain ⟨x,h,rfl⟩ := obj u
    exact ⟨⟨x,h⟩,⟨.refl _⟩⟩

theorem seq_apex :
    ((vert D (K := seq) 0).comp ((seq ⤇ D).ι seq.IsConst)).QEquiv :=
  apex D seq _ seq.stable_isConst 0
    (fun _ _ h _ => h.bijective_zero _) (fun u => ⟨_,seq.isConst_const u,rfl⟩)

theorem twr_apex :
    ((vert D (K := twr) 0).comp ((twr ⤇ D).ι twr.IsConst)).QEquiv :=
  apex D twr _ twr.stable_isConst 0
    (fun _ _ _ h => h.bijective_zero _) (fun u => ⟨_,twr.isConst_const u,rfl⟩)


end Gloss
end OAI.NumberTheory.Langlands.DG
