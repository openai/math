module

public import OAI.NumberTheory.Langlands.ED.Section.Geo.Noon
public import OAI.NumberTheory.Langlands.AG.QC.TensorLinear

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Section.Geo

open scoped Ac
open AG Mor
open LineData Division Division.Laws

variable [Curve]
variable {d e : Type} [Fintype d] [Fintype e] [IsScheme (TE d)] [IsScheme (TE e)]
variable {R : Ac} {T : Target R}


open _root_.CategoryTheory

def skyTensor (d : Type) [Fintype d] [IsScheme (TE d)] : BiAF (Sky d) (Sky d) (Sky d) where
  obj X Y := (q X).tensor (q Y)
  map f g := QC.tensorHom (m f) (m g)
  map_aid _ _ := QC.tensorHom_id ..
  map_seq f f' g g' := QC.tensorHom_comp (m f) (m g) (m f') (m g')
  add_map f f' g := QC.add_tensorHom (m f) (m f') (m g)
  map_add f g g' := QC.tensorHom_add (m f) (m g) (m g')

def skyPull (f : TE e ⟶ TE d) : AF (Sky d) (Sky e) :=
  Ac.ofAbelian.af (QC.pull f)

variable [IsScheme (TE (d ⊕ e))]

/-- Pull from the two factors and tensor. -/
def skyHorizon' (f : TE (d ⊕ e) ⟶ TE d) (g : TE (d ⊕ e) ⟶ TE e) : Horizon d e where
  wide := (skyTensor _).pre (skyPull f) (skyPull g)
  left {X} x := {
    bundle y := (QC.IsBundle.pull x f).tensor (QC.IsBundle.pull y g)
    short h := (h.pull g).tensor_left (QC.IsBundle.pull x f)
    linear Y a := by
      change QC.tensorHom ((QC.pull f).map (𝟙 (q X))) ((QC.pull g).map (a • 𝟙 (q Y))) =
        a • 𝟙 (((QC.pull f).obj (q X)).tensor ((QC.pull g).obj (q Y)))
      rw [Functor.map_smul,(QC.pull f).map_id,(QC.pull g).map_id,QC.tensorHom_smul,QC.tensorHom_id]
  }
  right {Y} y := {
    bundle x := (QC.IsBundle.pull x f).tensor (QC.IsBundle.pull y g)
    short h := (h.pull f).tensor (QC.IsBundle.pull y g)
    linear X a := by
      change QC.tensorHom ((QC.pull f).map (a • 𝟙 (q X))) ((QC.pull g).map (𝟙 (q Y))) =
        a • 𝟙 (((QC.pull f).obj (q X)).tensor ((QC.pull g).obj (q Y)))
      rw [Functor.map_smul,(QC.pull f).map_id,(QC.pull g).map_id,QC.smul_tensorHom,QC.tensorHom_id]
  }

variable (d e)

def skyHorizon : Horizon d e :=
  skyHorizon' (TE.restrict Sum.inl) (TE.restrict Sum.inr)

variable [OriginData] [LineData] [Division] [Realize]

def skyNoon : (skyHorizon d e).Noon where
  fuse x y := iso (boxIso x y)
  natural {x y v w} f g := by
    have h := congrArg (fun t => (boxIso x y).hom ≫ t) (realize_box f g)
    rw [Iso.hom_inv_id_assoc] at h
    exact h.symm

end OAI.NumberTheory.Langlands.ED.Section.Geo
