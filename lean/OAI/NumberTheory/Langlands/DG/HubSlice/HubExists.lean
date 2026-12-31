module

public import OAI.NumberTheory.Langlands.DG.Hub
public import OAI.NumberTheory.Langlands.DG.Strictify
import OAI.NumberTheory.Langlands.DG.HubSlice.HubBinary
import OAI.NumberTheory.Langlands.DG.PiDiagFF
import OAI.NumberTheory.Langlands.DG.DGCat.PiStable
import OAI.NumberTheory.Langlands.DG.Fibration

/-!
# Constructing hubs

Pack families via products before strictification. Unpack the binary
pullback of the resulting strict functors using layerwise equivalences.
-/

namespace OAI.NumberTheory.Langlands.DG.HubSlice

open CategoryTheory DGCat

-- The projections here transport through multiple reindexings of dg
-- categories. Unfolding declared constants earlier reduces elaboration cost.
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {A : DGCat.{0}}

private lemma prod_pi (C : I → DGCat.{0}) (k) :
    Prod (fun i => s (piProj C i) k) := by
  cases k with
  | none =>
    exact ⟨fun y => ⟨y,fun _ => ⟨.refl _⟩⟩,
      fun _ _ => ⟨fun _ _ h => piEval_ext (congrFun h),
        fun f => ⟨_,funext (piEval_piHom f)⟩⟩⟩
  | some K =>
    exact ⟨fun y => ⟨Diag.pi y, fun i => ⟨eqToIso (Diag.proj_pi y i)⟩⟩, piDiag_h C K⟩

variable {B C : I → DGCat.{0}}

private lemma strictify_pi [Stable A] [∀ i, Stable (C i)] [StrictifyLaw]
    (F : ∀ i, Enh A (C i)) :
    ∃ (D : DGCat.{0}) (_ : Stable D) (p : Strict D A) (f : Strict D (pi C)),
      (∀ k, (s p k).IsEquivalence) ∧
      ∀ i, Linked (fun k => s p k ⋙ e (F i) k) (fun k => s f k ⋙ s (piProj C i) k) := by
  let G : Enh A (pi C) := Diag.pi F
  obtain ⟨D,p,f,h,u,⟨a⟩⟩ := G.strictify
  refine ⟨D,h,p,f,?_,fun i => ?_⟩
  · rintro (_|K)
    · exact u.isEquivalence
    · exact (u.post K).isEquivalence
  · have z := linked (((piProj C i).post D.bar).h.mapIso a)
    have w : ((piProj C i).post A.bar).obj G = F i := Diag.proj_pi F i
    change Linked (e (((piProj C i).post D.bar).obj _)) (e (((piProj C i).post D.bar).obj _)) at z
    erw [Strict.post_comp, w, ← Strict.enh_comp, e_comp, e_comp,
      e_enh, e_enh, e_enh] at z
    exact z

public theorem hub_exists [Stable A] [∀ i, Stable (B i)] [∀ i, Stable (C i)] [StrictifyLaw]
    (F : ∀ i, Enh A (C i)) (G : ∀ i, Enh (B i) (C i)) :
    Nonempty (Hub F G) := by
  obtain ⟨X,_,u,f,l,α⟩ := strictify_pi F
  obtain ⟨Y,_,v,g,r,β⟩ := strictify_pi (fun i => (G i).comp (piProj B i).enh)
  obtain ⟨_,_,_,_,h⟩ := binary_exists f g
  refine slicing u (fun i => (piProj B i).comp v) (piProj C) h l
    (fun k => ?_) (prod_pi C) α (fun i => ?_)
  · simp only [s_comp]
    exact (prod_pi B k).pre _
  · specialize β i
    rw [e_comp,e_enh] at β
    rw [s_comp]
    exact β

end OAI.NumberTheory.Langlands.DG.HubSlice
