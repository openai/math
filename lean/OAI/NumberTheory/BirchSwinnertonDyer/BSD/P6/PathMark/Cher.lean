module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CharacterSteps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Space.Hyper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Hyper

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Generators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ladder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BundleIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt

/-!
First Chern staff.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark
open Character Dia

universe u v u' v'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
variable {X Y Z : C ⥤ QP ℚ}


namespace Character

open scoped BSD.Common.Analytic

private theorem deep (n : ℕ) :
    Sing.Deep ((VB.punctured (Fin n)).space.pt archQ) (2*n) := by
  let i := VB.puncturedι (Fin n)
  let e := BSD.Common.Sch.AffineSpace.homeo (Fin n) archQ
  let k := (e.isEmbedding.comp (i.hom.isOpenEmbedding_app archQ).isEmbedding).toHomeomorph
  exact Sing.Deep.homeo (k.trans
    (Homeomorph.setCongr (Set.ext (VB.punctured_range _ archQ)))) (Sing.Deep.punct n)

private theorem high {S T : QP ℚ} {u : S ⟶ T} {n : ℕ}
    (h : QP.LocallyProd u (VB.punctured (Fin n))) :
    Sing.High (u.pt archQ).hom.continuous (2*n) := by
  refine Sing.High.of_local fun y => ?_
  obtain ⟨V,m,o,k⟩ := h.exists_homeo archQ y
  refine ⟨V,o.mem_nhds m,fun W hw _ => ?_⟩
  obtain ⟨e,he⟩ := k W hw
  refine (deep n).of_product e.symm _ fun x => Subtype.ext ?_
  rw [← he,e.apply_symm_apply]
  rfl

open VRep

private def mast : Mast (VR.U 1) :=
  let g := VR.rank_taut 1
  let mStep (n : ℕ) := Gen.extend _ g (Fin n) (Fin (n+1))
    ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  { stage n := Gen.space _ g (Fin n)
    deck n := Gen.π _ g (Fin n)
    chart n := Gen.classify _ g (Fin n)
    next n := (mStep n).choose
    deck_next n := (mStep n).choose_spec.1
    chart_next n := (mStep n).choose_spec.2
    high _ _ := high (Gen.locallyProd _ _ _ _) }

private opaque box : {s // s = mast.staff} := ⟨_,rfl⟩

noncomputable def chern : Staff (VR.U 1) := box.val

private theorem chern_eq : chern = mast.staff := box.property

end Character

namespace VRep.Rank

variable {G : VRep X}

/-- First Chern operator. -/
abbrev c (g : G.Rank 1) (D : Dia C) : M (D.map X) (D.map X) :=
  chern.tag g D

variable (g : G.Rank 1) (D : Dia C)

theorem pure_c : (g.c D).Pure 2 1 := by
  rw [c,chern_eq]
  exact mast.pure_op _


open Gen Functor

-- Use the Blueprint carrier and its precomposition law, for cheap
-- conversion of the section witness.
private theorem pre_pre {B W : QP ℚ} {H : VB B}
    (b : Blueprint G H W) (K : J ⥤ C)
    {R : Type*} [Category* R] (N : R ⥤ J) :
    (b.pre K).pre N = b.pre (N ⋙ K) := by rfl

private theorem lifts {I : Type} [Finite I] (K : C ⥤ VR 1) :
    Template.Lifts _ I ((template _ (VR.rank_taut 1) I).pre K) := by
  rw [template,pre_pre]
  exact Template.lifts_sealedGen _ _


private theorem section_of_lifts {I : Type} [Finite I] (b : Template G I)
    (K : J ⥤ C) (h : Template.Lifts _ I (b.pre K))
    (t : K ⋙ X ⟶ psBase J I)
    (e : G.pre K ≅ (psHyper J I).pull t) :
    ∃ s : K ⋙ X ⟶ K ⋙ b.space,
      s ≫ whiskerLeft K b.π = 𝟙 _ ∧ s ≫ whiskerLeft K b.classify = t :=
  h (𝟙 _) t e

theorem c_generated {n} (t : X ⟶ psBase C (Fin n))
    (e : G ≅ (psHyper C (Fin n)).pull t) :
    g.c D = (D.land t).act (Space.hyper n) := by
  obtain ⟨s,d,k⟩ := section_of_lifts (template _ (VR.rank_taut 1) (Fin n))
    (G.lift g) (lifts _) t e
  rw [c,chern_eq]
  exact mast.section_op (G.lift g) t s d k D

theorem generate (g : G.Rank 1) (D : Dia C) :
    ∃ (Y : C ⥤ QP ℚ) (u : Y ⟶ X) (n : ℕ) (t : Y ⟶ psBase C (Fin n)),
      (D.mStep u).Epi ∧ Nonempty (G.pull u ≅ (psHyper C (Fin n)).pull t) := by
  obtain ⟨n,p⟩ := mast.exists_epi (D.map (G.lift g))
  exact ⟨_,Gen.π G g (Fin n),n,Gen.classify G g (Fin n),p,⟨Gen.iso ..⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Rank
