module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Discontinuous
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Op
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GodementResolution

/-! # The resolution operation for computing hypercohomology -/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {X : Spc}

namespace Site

variable (S : Site)

-- Keep the package sealed even when checking downstream declarations
-- with full bodies visible. Cast reduction can otherwise incur very
-- costly definitional comparisons through the concrete resolution.
private opaque package :
    { p : (Σ o : Op, Op.identity.Hom o) //
      p = ⟨S.η.powers.total, S.η.powers.aug⟩ } :=
  ⟨_, rfl⟩

/-- The Godement resolution, with Alexander–Whitney pairing. -/
def resolution : Op := S.package.val.1

/-- The coaugmentation. -/
def coaug : Op.identity.Hom S.resolution := S.package.val.2

private lemma discontinuous_G (A : Coeff X) (i) :
    ((S.G.obj A).term i).Discontinuous S := by
  refine ⟨{ pt := fun p => (A.stalk S p.x).X i
            coord := fun hu => AddMonoidHom.pi (fun q => (coord A hu q.x rfl).f i)
            natural := fun g hu hv s q => coord_res A hu hv g rfl _ rfl _ rfl rfl i s
            bij := ?_ }⟩
  intro Y u hu
  constructor
  · intro s t e
    funext q
    exact (base_coord A hu q.x rfl i s).symm.trans
      ((congrArg _ (congrFun e q)).trans (base_coord A hu q.x rfl i t))
  · intro g
    exact ⟨fun q => (A.base S u rfl).f i (g q), funext fun q =>
      (A.base_bijective S hu rfl i).1 (base_coord A hu q.x rfl i _)⟩

end Site

private lemma CoOp.discontinuous (O : CoOp) (S : Site) (A : Coeff X)
    (h : ∀ m j, (((O.term (m+1)).obj A).term j).Discontinuous S)
    (n) : ((O.total.obj A).term n).Discontinuous S := by
  refine Psh.Discontinuous.of_pi
    (fun k : ↥(Finset.antidiagonal n) => h k.val.1 k.val.2)
    (fun k => ⟨fun _ => Pi.evalAddMonoidHom _ k, fun _ _ _ => rfl⟩)
    (fun _ _ _ => bijective_id)

namespace Site

variable (S : Site) {A B C : Coeff X}

lemma discontinuous_resolution (A : Coeff X) (n) :
    ((S.resolution.obj A).term n).Discontinuous S := by
  unfold resolution
  rw [S.package.property]
  exact S.η.powers.discontinuous S A
    (fun m j => S.discontinuous_G ((S.G.power m).obj A) j) n

lemma local_coaug (A : Coeff X) : (S.coaug.app A).Local S := by
  unfold coaug resolution
  rw [S.package.property]
  exact S.local_resolution A

lemma qi_resolution {f : A.Hom B} (h : f.Local S) :
    (S.resolution.mapX f).atX.QI := by
  unfold resolution
  rw [S.package.property]
  exact S.resolution_qi h

lemma ses_resolution {f : A.Hom B} {g : B.Hom C} (h : Coeff.LocalSES S f g) :
    Cx.SES (S.resolution.mapX f).atX (S.resolution.mapX g).atX := by
  unfold resolution
  rw [S.package.property]
  exact S.resolution_ses h

end Site
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
