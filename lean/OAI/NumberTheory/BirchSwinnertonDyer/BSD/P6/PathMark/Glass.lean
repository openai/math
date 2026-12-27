module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chern
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rooms

/-!
The tensor product law for the first Chern operator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.PathMark
open BSD.Plate Dia Character

universe u v u' v'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
variable {X Y Z : C ⥤ QP ℚ}


namespace VRep

theorem pick_surj {I : Type} [Finite I] (X : C ⥤ QP ℚ) (i : I) : Surj (pick X i) :=
  fun _ _ x => ⟨fun _ => x,rfl⟩

theorem Rank.c_one (X : C ⥤ QP ℚ) (D : Dia C) : (one_rank X).c D = 0 := by
  have h := pick_surj X (0 : Fin 1)
  obtain ⟨t,q⟩ := ps_lift (one_rank X) h
  simpa using (one_rank X).c_pow_zero D t (q.iso h) le_rfl

def fixedTensor {S : QP ℚ} (L H : VB S) :
    fixed C (L.tensor H) ≅ (fixed C L).tensor (fixed C H) :=
  ofArrows _ _ (fun _ => .refl _) (fun _ => (tensor_id _ _).symm)

/-- Reflexive; spelling out can speed up conversion. -/
def compPull (G : VRep Z) (u : X ⟶ Y) (v : Y ⟶ Z) :
    (G.pull v).pull u ≅ G.pull (u ≫ v) :=
  .refl _

def tensorPull (G H : VRep Y) (u : X ⟶ Y) :
    (G.pull u).tensor (H.pull u) ≅ (G.tensor H).pull u :=
  .refl _

end VRep

namespace VB.Rank

variable {S T : QP ℚ}

theorem first_one (S : QP ℚ) : (one_rank S).first = 0 := by
  have h : (one_rank S).c = 0 :=
    VRep.Rank.c_one ((Functor.const _).obj S) click
  rw [first,h,M.zero_comp]

private theorem point_ps {n} (u : QP.trivial ℚ ⟶ Space n) :
    Nonempty ((psHyper (Fin n)).pull u ≅ one _) := by
  let l := (ps_rank _).pull u
  let q := (psQuot _).pull u
  let x : (QP.trivial ℚ).space.All := ⟨archQ,()⟩
  obtain ⟨i,h⟩ := (surj_free l q).mp ((ps_surj _).pull u) x
  have : IsIso (gen _ i ≫ q) := (isIso_section l _).mpr (fun y => ?_)
  · exact ⟨(asIso (gen _ i ≫ q)).symm⟩
  · have e : y = x := by
      obtain ⟨a,z⟩ := y
      obtain rfl : a = archQ := Subsingleton.elim ..
      rfl
    exact e ▸ h


variable {L H : VB S} (l : L.Rank 1) (h : H.Rank 1)

theorem first_iso (e : L ≅ H) : l.first = h.first := by
  simpa using l.first_pull h (𝟙 S) e

theorem first_pre (u : T ⟶ S) : M.of u ≫ᵐ l.first = (l.pull u).first :=
  ((l.pull u).first_pull l u (.refl _)).symm

private theorem axis (u : T ⟶ S)
    (e : Nonempty (L.pull u ≅ one _) ∨ Nonempty (H.pull u ≅ one _)) :
    M.of u ≫ᵐ ((l.tensor h).first - (l.first + h.first)) = 0 := by
  rw [M.comp_sub,M.comp_add,sub_eq_zero,first_pre,first_pre,first_pre]
  rcases e with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · rw [(l.pull u).first_iso (one_rank _) e,first_one,zero_add]
    exact first_iso _ _ (tensorIso e (.refl (H.pull u)) ≪≫ leftUnit _)
  · rw [(h.pull u).first_iso (one_rank _) e,first_one,add_zero]
    exact first_iso _ _ (tensorIso (.refl (L.pull u)) e ≪≫ rightUnit _)


open ProdCat

private theorem tensor_axes (n m : ℕ) :
    let x := (ps_rank _).pull (ProdCat.fst (Space n) (Space m))
    let y := (ps_rank _).pull (ProdCat.snd (Space n) (Space m))
    (x.tensor y).first = x.first + y.first := by
  intro x y
  apply sub_eq_zero.mp
  refine Space.axes n m ((x.tensor y).pure_first.sub (x.pure_first.add y.pure_first))
    (fun v => axis x y _ (.inl ?_)) (fun v => axis x y _ (.inr ?_))
  · exact ⟨pullIso (point_ps v).some ((Space n ×ᶜ Space m).toTrivial)⟩
  · exact ⟨pullIso (point_ps v).some ((Space n ×ᶜ Space m).toTrivial)⟩

end VB.Rank


namespace VRep.Rank

open Functor ProdCat

variable {S T : QP ℚ} {G H : VRep X} (g : G.Rank 1) (h : H.Rank 1) (D : Dia C)

/-- Compute if pulled from a globally generated line. -/
theorem c_sheet {L : VB S} (l : L.Rank 1)
    (t : X ⟶ (const C).obj S) (e : G ≅ (fixed C L).pull t)
    {n} (v : S ⟶ Space n) (i : L ≅ (VB.psHyper (Fin n)).pull v) :
    g.c D = (D.land t).act l.first := by
  have p := (fixedF C _).mapIso i ≪≫ fixedPull _ _
  rw [l.first_generated v i,← Land.post_act]
  exact g.c_generated D (t ≫ (const C).map v) (e ≪≫ pullIso p t ≪≫ compPull _ t _)

private def pair (t : X ⟶ (const C).obj S) (v : X ⟶ (const C).obj T) :
    X ⟶ (const C).obj (S ×ᶜ T) where
  app i := QP.prodLift (t.app i) (v.app i)
  naturality _ _ f := QP.prod_ext (t.naturality f) (v.naturality f)


private theorem tensor_generated
    {n m} (t : X ⟶ psBase C (Fin n)) (v : X ⟶ psBase C (Fin m))
    (e : G ≅ (psHyper C (Fin n)).pull t)
    (f : H ≅ (psHyper C (Fin m)).pull v) :
    (g.tensor h).c D = g.c D + h.c D := by
  let a := ProdCat.fst (Space n) (Space m)
  let b := ProdCat.snd (Space n) (Space m)
  let L := (VB.psHyper _).pull a
  let N := (VB.psHyper _).pull b
  let x : L.Rank 1 := (VB.ps_rank _).pull a
  let y : N.Rank 1 := (VB.ps_rank _).pull b
  let p := pair t v
  let e' : G ≅ (fixed C L).pull p :=
    e ≪≫ (compPull (psHyper _ _) p ((const C).map a)).symm ≪≫
      pullIso (fixedPull (VB.psHyper _) a).symm p
  let f' : H ≅ (fixed C N).pull p :=
    f ≪≫ (compPull (psHyper _ _) p ((const C).map b)).symm ≪≫
      pullIso (fixedPull (VB.psHyper _) b).symm p
  let q : G.tensor H ≅ (fixed C (L.tensor N)).pull p :=
    tensorIso e' f' ≪≫ tensorPull _ _ p ≪≫ pullIso (fixedTensor L N).symm p
  obtain ⟨_,u,⟨i⟩⟩ := VB.exists_segre a b
  rw [g.c_sheet D x p e' a (.refl _), h.c_sheet D y p f' b (.refl _),
    (g.tensor h).c_sheet D (x.tensor y) p q u i]
  have k : (x.tensor y).first = x.first + y.first := VB.Rank.tensor_axes n m
  rw [k,_root_.map_add]


private theorem pull_tensor (u : Y ⟶ X) :
    (D.mStep u).Sync (((g.pull u).tensor (h.pull u)).c D) ((g.tensor h).c D) :=
  (g.tensor h).c_pull u D

theorem c_tensor : (g.tensor h).c D = g.c D + h.c D := by
  obtain ⟨_,u,n,t,hu,⟨e⟩⟩ := g.generate D
  obtain ⟨_,z,m,v,hz,⟨f⟩⟩ := (h.pull u).generate D
  apply (pull_tensor g h D (z ≫ u)).left (by rw [step_comp]; exact hz.comp hu)
    ((g.c_pull _ D).add (h.c_pull _ D))
  exact tensor_generated _ _ D (z ≫ t) v (pullIso e z ≪≫ compPull _ _ _) f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Rank
