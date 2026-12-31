module

public import OAI.NumberTheory.Langlands.DG.Cell.Paint.PaintSolve
public import OAI.NumberTheory.Langlands.DG.Cell.Negative
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
public import OAI.NumberTheory.Langlands.DG.BarInd

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}

open CategoryTheory Diag

variable {C : DGCat.{0}} {D : DGCat}

theorem neg_enhance (h : C.bar.Negative)
    (f : C.Obj ⥤ D.Obj) [f.Additive] (n : Paint.Vanishing C.eta f) :
    ∃ F : Enh C D, F.h = f := by
  obtain ⟨b,hb⟩ := Paint.diagram h n
  refine ⟨b.out,Functor.hext (fun _ => rfl) ?_⟩
  intro X Y x
  obtain ⟨z,rfl⟩ := C.π_surjective x
  rw [DGCat.Obj.h_map_arm,hb,C.eta_arm_single]

theorem map_eta_arm (F : Enh C D) {i j} {a : C.bar.edge i j} (ha : C.bar.Arrow a) :
    F.h.map (C.eta.arm ha) = F.arm ha := by
  have e : (F.comp C.eta).arm ha ≍ F.arm ha := by rw [F.comp_eta]
  exact (F.comp_arm C.eta ha).symm.trans (eq_of_heq e)

theorem neg_bijective (h : C.bar.Negative) (F G : Enh C D)
    (n : ∀ X Y t, t < 0 → Subsingleton ((D.hom (F.ob X) (G.ob Y)).H t)) :
    Function.Bijective ((underlying C D).map (X := F) (Y := G)) := by
  constructor
  · intro u v e
    exact atV_injective h n u v (fun i => NatTrans.congr_app e i)
  intro u
  change F.h ⟶ G.h at u
  obtain ⟨v,hv⟩ := atV_lift (x := F) (y := G) h n u.app
    (fun ha => by rw [← map_eta_arm F ha,← map_eta_arm G ha]; exact u.naturality _)
  exact ⟨v,NatTrans.ext (funext hv)⟩

end Cell
end OAI.NumberTheory.Langlands.DG
