module

public import OAI.NumberTheory.Langlands.DG.KillSpec.KillTest
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Curtain
import OAI.NumberTheory.Langlands.LatticeModifications.Test.High
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.StableOrth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


namespace Rees.Curtain

variable {A : Type} [SmallCategory A] [Preadditive A]
    {K : Shape} (r : Curtain A K) (p : A → Prop)
    {C : DGCat.{0}} (x : Diag K C) (D : DGCat.{0})

private theorem trans_hext {X Y : Type} [SmallCategory X] [SmallCategory Y]
    {F G F' G' : X ⥤ Y} {α : F ⟶ G} {β : F' ⟶ G'}
    (a : F = F') (b : G = G') (e : ∀ i, α.app i ≍ β.app i) : α ≍ β := by
  subst F' G'
  exact heq_of_eq (NatTrans.ext (funext fun i => eq_of_heq (e i)))

private theorem on_comp (F : Enh C D) :
    (r.on p D).obj (F.comp x) = (r.on p C).obj x ⋙ F.h := by
  change FullDom.inc p ⋙ (r.view D).obj (F.comp x) = _
  rw [view_comp]
  rfl

private theorem pre_on :
    (x.pre D).h ⋙ r.on p D =
      underlying C D ⋙ (Functor.whiskeringLeft _ _ _).obj ((r.on p C).obj x) := by
  refine Functor.hext (r.on_comp p x D) ?_
  intro F G α
  refine trans_hext (r.on_comp p x D F) (r.on_comp p x D G) ?_
  intro i
  have e := r.view_app ((x.pre D).h.map α) i.val
  rw [atV_pre] at e
  exact heq_of_eq e

variable [Stable C] [Linear ℚ A] [Stable D]

theorem says_of_presented {neg}
    (q : (x.pre D).QFF)
    (s : Function.Surjective (x.pre D).h.obj)
    (g : C.Generates ((r.on p C).obj x).obj)
    (pr : Presented C D ((r.on p C).obj x) neg) : r.Says p neg D where
  generates F t ht h i := by
    obtain ⟨F,rfl⟩ := s F
    exact g (ht.comap F.exact) (fun a => h a.val a.ok) (x.ob i)
  noNeg {F G} h := by
    obtain ⟨F,rfl⟩ := s F
    obtain ⟨G,rfl⟩ := s G
    exact q.noNeg.mp (pr.noNeg fun a b => h a.val b.val a.ok b.ok)
  realize f := by
    rw [← pr.iff_iso]
    constructor
    · rintro ⟨F,e⟩
      obtain ⟨F,rfl⟩ := s F
      exact ⟨F, by rw [← on_comp]; exact e⟩
    · rintro ⟨F,e⟩
      exact ⟨F.comp x, by rwa [on_comp]⟩

  bijective {F G} h := by
    obtain ⟨F,rfl⟩ := s F
    obtain ⟨G,rfl⟩ := s G
    have t : Function.Bijective (((x.pre D).h ⋙ r.on p D).map (X := F) (Y := G)) := by
      rw [pre_on]
      exact pr.bijective (fun a b => h a.val b.val a.ok b.ok)
    exact (Function.Bijective.of_comp_iff _ (q.bijective F G)).mp t

end Rees.Curtain

open Rees
namespace Test

variable {ι : Type} (S : Test ι)

@[instance_reducible]
def curtain : Curtain S.Packet S.T.bar where
  A := S.T
  ι := .id _
  gen := S.gen
  add := inferInstance

theorem curtain_view (D : DGCat.{0}) :
    S.curtain.view D = underlying S.T D ⋙ (Functor.whiskeringLeft _ _ _).obj S.gen := by
  unfold Curtain.view curtain
  dsimp only
  rw [Shape.Hom.id_pull, Strict.id_h]
  rfl

theorem curtain_view_obj {D : DGCat.{0}} (F : Enh S.T D) :
    (S.curtain.view D).obj F = S.gen ⋙ F.h := by rw [curtain_view]; rfl

private theorem qid (D : DGCat) : (Strict.id D).QFF := by
  intro x y n
  have e : (@(Strict.id D).map x y).homology n = LinearMap.id := by
    apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective _ z
    rfl
  rw [e]
  exact Function.bijective_id

theorem ResolvesOn.curtain [RoofLaw] {S : Test ι} {p} (h : S.ResolvesOn p) :
    S.curtain.Resolves p := by
  have e : (S.curtain.on p S.T).obj S.T.eta = S.genOn p := by
    change FullDom.inc p ⋙ (S.curtain.view S.T).obj S.T.eta = _
    rw [curtain_view_obj, DGCat.eta_h]
    rfl
  refine ⟨S.nullOn p, fun D _ => S.curtain.says_of_presented p S.T.eta D ?_ ?_ ?_ ?_⟩
  · rw [DGCat.Obj.eta_pre]; exact qid _
  · rw [DGCat.Obj.eta_pre]; exact Function.surjective_id
  · exact h.gen
  · rw [e]; exact h.presented D

end Test
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.DG.KillSpec

open _root_.CategoryTheory LatticeModifications.Rees

variable {A : Type} [SmallCategory A] [Preadditive A] [Linear ℚ A]
    (k : KillSpec (cpx A))

@[instance_reducible]
def curtain : Curtain A k.shape where
  A := cpx A
  ι := k.incl
  gen := cpx.ι A
  add := inferInstance

theorem resolves_curtain [RoofLaw] {p : A → Prop} (h : k.test.ResolvesOn p) :
    k.curtain.Resolves p := by
  let x : Diag k.shape k.test.T := k.shape.ι
  refine ⟨k.test.nullOn p, fun D _ => k.curtain.says_of_presented p x D ?_ ?_ ?_ ?_⟩
  · exact (k.shape.hull_trivFib D).2.1
  · exact (k.shape.hull_trivFib D).obj_surjective
  · exact h.gen
  · exact h.presented D

end OAI.NumberTheory.Langlands.DG.KillSpec
