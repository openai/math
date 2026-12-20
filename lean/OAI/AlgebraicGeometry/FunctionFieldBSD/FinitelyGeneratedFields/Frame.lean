module

public import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Concentrated


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

variable {X Y X' Y' : Scheme.{0}}

/-- A trivialization of a sheaf on a closed subscheme.
This data identifies A with the direct image of the constant sheaf. -/
structure ClosedFrame (A : AbSh (EtSite X)) (j : Y ⟶ X)
    (R : Type) [AddCommGroup R] where
  gen (p : X.GeomPt) : R →+ A.stalk p
  reg (r : R) : A.sheets.Global (fun p => gen p r)
  bij (p : X.GeomPt) : p.center ∈ Set.range j → Bijective (gen p)
  outside (p : X.GeomPt) : p.center ∉ Set.range j → Subsingleton (A.stalk p)

namespace ClosedFrame

variable {A : AbSh (EtSite X)} {A' : AbSh (EtSite X')} {j : Y ⟶ X} {j' : Y' ⟶ X'}
  {R R' : Type} [AddCommGroup R] [AddCommGroup R']
  (F : ClosedFrame A j R) (F' : ClosedFrame A' j' R')

def stalkGen (p : Y.GeomPt) : R ≃+ A.stalk (EtSite.map j p) :=
  AddEquiv.ofBijective _ (F.bij _ ⟨p.center,rfl⟩)

@[implicit_reducible]
def read : A.Arrow (AbSh.const (EtSite Y) R) where
  base := EtSite.map j
  app p := (F.stalkGen p).symm.toAddMonoidHom
  map := by
    have h : (AbSh.const (EtSite Y) R).sheets.Map ((EtSite.map j).pullSheets A.sheets)
        (fun p => F.stalkGen p) :=
      Sheets.map_from_const fun r => (EtSite.map j).pull_global (F.reg r)
    refine h.of_surjective (fun p => (F.stalkGen p).surjective) ?_
    change (AbSh.const (EtSite Y) R).sheets.Map
      (AbSh.const (EtSite Y) R).sheets (fun p x => (F.stalkGen p).symm (F.stalkGen p x))
    simp only [AddEquiv.symm_apply_apply]
    exact .id _

lemma read_gen (p : Y.GeomPt) (x : R) :
    F.read.app p (F.gen _ x) = x :=
  (F.stalkGen p).symm_apply_apply x

lemma cast_gen (p q : X.GeomPt) (e : p=q) (x : R) :
    (e ▸ F.gen p x : A.stalk q) = F.gen q x := by subst q; rfl

lemma read_square (a : A.Arrow A') (g : Y' ⟶ Y)
    (w : (EtSite.map j).comp (EtSite.map g) = a.base.comp (EtSite.map j'))
    (l : R →+ R') (hl : ∀ p r, a.app p (F.gen _ r) = F'.gen p (l r)) :
    (AbSh.Arrow.const (EtSite.map g) l).comp F.read = F'.read.comp a := by
  refine AbSh.Arrow.ext_apply w fun p e x => ?_
  obtain ⟨r,rfl⟩ := (F.bij _ (show _ ∈ Set.range j from ⟨g p.center,rfl⟩)).2 x
  rw [cast_gen]
  change l (F.read.app (EtSite.map g p) (F.gen _ r)) = F'.read.app p (a.app _ (F.gen _ r))
  rw [hl, read_gen, read_gen]

open AbSh.single

variable [EtIntegralBC.{0}] [IsClosedImmersion j] [IsClosedImmersion j']

lemma bijective_read (i : ℤ) : Bijective (F.read.H i) := by
  refine (F.read.single 0).rg_qiso_of_closed_support j rfl (boundedBelow ..) ?_ ?_ i
  · intro p
    have h : Bijective (F.read.app p) := (F.stalkGen p).symm.bijective
    exact Cx.Hom.qiso_of_bijective _ fun d =>
      ⟨Cx.single.map_f_injective 0 d _ h.1, Cx.single.map_f_surjective 0 d _ h.2⟩
  · intro p hp d
    change Subsingleton ((Cx.single 0 (A.stalk p)).H d)
    have := F.outside p hp
    obtain rfl | hd := eq_or_ne d 0
    · exact (Cx.single.HEquiv 0 (A.stalk p)).injective.subsingleton
    · have := Cx.single.subsingleton (A := A.stalk p) hd
      infer_instance

def equiv (i : ℤ) : A.H i ≃+ Et.cohom R Y i :=
  have h : (toConst (EtSite Y) 0 R).Qiso :=
    fun _ => Cx.Hom.qiso_of_bijective _ fun _ => bijective_id
  (AddEquiv.ofBijective _ (F.bijective_read i)).trans (AddEquiv.ofBijective _ (h.rg i))


lemma natural (a : A.Arrow A') (g : Y' ⟶ Y)
    (w : (EtSite.map j).comp (EtSite.map g) = a.base.comp (EtSite.map j'))
    (l : R →+ R') (hl : ∀ p r, a.app p (F.gen _ r) = F'.gen p (l r))
    (i : ℤ) (x) :
    F'.equiv i (a.H i x) =
      (Et.post Y' l).H i ((Et.pull R g).H i (F.equiv i x)) := by
  change (toConst (EtSite Y') 0 R').rg.H i (F'.read.H i (a.H i x)) = _
  rw [← AddMonoidHom.comp_apply _ (a.H i), ← AbSh.Arrow.comp_H,
    ← F.read_square F' a g w l hl, AbSh.Arrow.comp_H, AddMonoidHom.comp_apply,
    ← AddMonoidHom.comp_apply _ ((Et.pull R g).H i), ← Cx.Hom.comp_H, Et.rg_post_pull]
  simpa only [CxSh.Hom.rg_arrow] using!
    CxSh.rg_square (toConst_natural 0 (EtSite.map g) l) i (F.read.H i x)

end ClosedFrame
end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld
