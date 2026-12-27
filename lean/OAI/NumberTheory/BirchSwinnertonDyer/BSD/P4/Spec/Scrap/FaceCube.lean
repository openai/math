module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Faces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitCube

/-! # The specification cube on the internal face limit -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Scrap

open CategoryTheory Limits
open BSDSpec.Ports
open P3

variable {C : Type 1} [LargeCategory C] [Abelian C] [HasLimitsOfSize.{0,0} C]

section

open SharedCat Stars BSDSpec.Laurent

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {D : Dock B}
variable (H : D.Obj ⥤ C) (Y Z : Test ⥤ D.Obj)

abbrev window := rock.symm.monotone.functor ⋙ Y ⋙ H

variable (F : FaceLimit (window H Y))

def faceCube : Cube Y H where
  F := F.diagram
  chain := (cube ℕ).cochain F.diagram
  π := (cube ℕ).π F.diagram
  zero _ _ h := (cube ℕ).π_zero _ h
  product_term n _ w :=
    ⟨(cube ℕ).lift F.diagram n w, (cube ℕ).lift_π _ w,
      fun _ hl => (cube ℕ).π_ext _ fun s h =>
        (hl s h).trans ((cube ℕ).lift_π _ w s h).symm⟩
  alternating n s := by
    rw [Cell.d_π, ← SplitCube.D_edges, SplitCube.D_apply]
    exact Finset.sum_congr rfl (fun _ hi => SplitCube.up_eq _ _ (Adds.of_mem hi))
  proj x h := F.proj (rock x) h
  restrict le x h := F.map_proj le (rock x) h
  cone f hx _ := F.proj_map (rock.monotone.functor.map f) hx
  exact_face s T w hw := by
    obtain ⟨l,hl⟩ := F.liftExists (s := s) (fun x h => w (rock.symm x) h)
      (fun f hx hy => hw (rock.symm.monotone.functor.map f) hx hy)
    exact ⟨l,fun x h => hl (rock x) h,
      fun _ hh => F.hom_ext fun x h => (hh (rock.symm x) h).trans (hl x h).symm⟩
  larger_faces s hs T w hw := by
    obtain ⟨l,hl⟩ := F.postExists hs (fun x h => w (rock.symm x) h)
      (fun f hx => hw (rock.symm.monotone.functor.map f) hx _)
    exact ⟨l,fun x h => hl (rock x) h⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Scrap
