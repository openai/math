module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected

/-!
# Punctured elliptic curve: push back to the filled-in degree one
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter _root_.Topology Topology

namespace Waterline
variable (E : EC ℚ)

open scoped Common.Analytic

theorem sap_miss : (0 : E.pt archQ) ∉ Set.range (E.sap.ι.pt archQ) := by
  change _ ∉ Set.range (E.sap.ι.hom.app archQ)
  rw [E.sap_range]
  exact fun h => h rfl

theorem low_of_miss (p : E.qp.Pool)
    (miss : (0 : E.pt archQ) ∉ Set.range (p.ι.pt archQ)) :
    p.obj.BQ.LE 1 := by
  intro n hn x hx
  apply Scene.top_zero_field
    ((E.qp_dim.of_etale p.ι).cdim (r := archQ)) _ (by omega) hx
  intro y h
  have op := p.ι.hom.isOpenEmbedding_app archQ
  have : ConnectedSpace (E.qp.space.pt archQ) := E.connected_pt archQ
  have := E.qp.space.t2Space_pt archQ
  have := p.obj.space.locallyPathConnected_pt archQ
  have eq := IsClopen.eq_univ (s := p.ι.hom.app archQ '' connectedComponent y)
    ⟨(h.image op.continuous).isClosed, op.isOpenMap _ isOpen_connectedComponent⟩
    (Set.Nonempty.image _ ⟨_, mem_connectedComponent⟩)
  exact miss (Set.image_subset_range (p.ι.hom.app archQ) (connectedComponent y) (by rw [eq]; trivial))

theorem sap_le : E.sap.obj.BQ.LE 1 :=
  low_of_miss E E.sap (sap_miss E)

abbrev oneD (X : QP ℚ) := (Dia.of X).cordNQ 1

@[instance_reducible]
def sapEq : E.qp.cordOne.space ≃ₗ[ℚ] E.sap.obj.BQ.slice 1 :=
  LinearEquiv.ofBijective
    ((Dia.ofHom E.sap.ι).BQPiece 1 1 (add_zero _))
    (E.sap_pull_bijective archQ ℚ)

theorem sapOver :
    E.qp.cordOne.OverQ (oneD E.sap.obj) (sapEq E) :=
  (Dia.ofHom E.sap.ι).cordBQPiece 1 1 (add_zero _)

def sapBack : E.sap.obj.BQ →ₗ[ℚ] E.qp.cordOne.space :=
  (sapEq E).symm.toLinearMap ∘ₗ E.sap.obj.BQ.sliceProjLinear ℚ 1

theorem sapHom :
    (Dia.of E.sap.obj).cordQ.HomQ E.qp.cordOne (sapBack E) :=
  (sapOver E).symm.comp ((Dia.of E.sap.obj).projQ 1)

theorem sapBack_inv (x : E.sap.obj.BQ)
    (h : E.sap.obj.BQ.Deg 1 x) :
    ((sapEq E (sapBack E x)).val : E.sap.obj.BQ) = x :=
  (congrArg Subtype.val ((sapEq E).apply_symm_apply _)).trans h.eq

theorem push_sap {w} (z : M (Dia.of E.sap.obj) M.point) :
    ((sapOver E).twist w).push (((sapHom E).twist w).push (z.rail w)) =
      z.spark 1 w := by
  rw [M.spark_eq, Cord.Hom.push_push]
  refine LinearMap.congr_fun (Cord.Hom.push_congr _ _
    (fun _ => LinearMap.ext fun x => ?_)) _
  exact (sapEq E).apply_symm_apply _

variable {E} {Z : QP ℚ}

def see₁ (o : Z ⟶ E.sap.obj) : E.qp.cordOne.space →ₗ[ℚ] Z.BQ.slice 1 :=
  (Dia.ofHom o).BQPiece 1 1 (add_zero _) ∘ₗ (sapEq E).toLinearMap

theorem see₁_hom (o : Z ⟶ E.sap.obj) :
    E.qp.cordOne.HomQ (oneD Z) (see₁ o) :=
  ((Dia.ofHom o).cordBQPiece ..).comp (sapOver E)

def see (o : Z ⟶ E.sap.obj) : E.qp.cordOne.space →ₗ[ℚ] Z.BQ :=
  Cord.into _ _ ∘ₗ see₁ o

theorem see_hom (o : Z ⟶ E.sap.obj) :
    E.qp.cordOne.HomQ (Dia.of Z).cordQ (see o) :=
  ((Dia.of Z).inclQ 1).comp (see₁_hom o)

theorem see_back (o : Z ⟶ E.sap.obj)
    (x : E.sap.obj.BQ) (h : E.sap.obj.BQ.Deg 1 x) :
    see o (sapBack E x) = o.BQ x :=
  congrArg (o.BQ ·) (sapBack_inv E x h)

theorem see₁_injective (o : Z ⟶ E.sap.obj)
    (detect : ∀ {x : E.sap.obj.BQ}, E.sap.obj.BQ.Deg 1 x → o.BQ x = 0 → x = 0) :
    Function.Injective (see₁ o) := by
  refine (injective_iff_map_eq_zero _).mpr fun x h => (sapEq E).injective ?_
  rw [map_zero]
  exact Subtype.ext (detect (DG.mem_slice.mp (sapEq E x).property)
    (congrArg Subtype.val h))

theorem see_inj (o : Z ⟶ E.sap.obj) (w : ℤ)
    (inj : Function.Injective
      (Cord.Hom.push (X := Cord.unit meshQ) ((see₁_hom o).twist w))) :
    Function.Injective
      (Cord.Hom.push (X := Cord.unit meshQ) ((see_hom o).twist w)) := by
  let hi := ((Dia.of Z).inclQ 1).twist w
  let hp := ((Dia.of Z).projQ 1).twist w
  intro x y h
  apply inj
  apply hi.push_injective hp
  · intro _
    refine LinearMap.ext fun a => Subtype.ext ?_
    exact (DG.mem_slice.mp a.property).eq
  rw [Cord.Hom.push_push,Cord.Hom.push_push]
  exact h
end Waterline

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
