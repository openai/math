module

public import OAI.NumberTheory.Langlands.AG.ChowRat.Cross
public import OAI.NumberTheory.Langlands.AG.G.RREtale
public import OAI.NumberTheory.Langlands.AG.Product
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChargeIsoAPI.ChargeIso
public import OAI.NumberTheory.Langlands.AG.BuildModel

public import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.ChowBuild.PointRR
import OAI.NumberTheory.Langlands.AG.QC.QCLocus

/-!
# Tools for global branch calibration
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG


namespace ChowRat
namespace CrossProof

open Langlands

open Space ChowBuild

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)]
variable [Orientation k] [ChowCharge k]

/-- Package the many ingredients for convenience. -/
class Gear : Prop where
  [getChowField : ChowField k]
  [getRefinement : Refinement k]
  [getCycleAPI : CycleAPI k]
  [getChowModelAPI : ChowModelAPI k]
  [getCarrierAPI : CarrierAPI k]
  [getChowPointAPI : ChowPointAPI k]
  [getFlatAPI : FlatAPI k]
  [getQPFlatAPI : QPFlatAPI k]
  [getProjChowAPI : ProjChowAPI k]
  [getChargeAPI : ChargeAPI k]
  [getChargeRRAPI : ChargeRRAPI k]
  [getChargeIsoAPI : ChargeIsoAPI k]
  [getGComparison : GComparison k]
  [getRRPushAPI : RRPushAPI k]
  [getRRFlatAPI : RRFlatAPI k]
  [getRootGeoAPI : RootGeoAPI k]
  [getGRootAPI : GRootAPI k]
  [getGBasic : GBasic k]
  [getGPushAPI : GPushAPI k]
  [getCapAPI : CapAPI k]
  RR : AnchorRR k

attribute [scoped instance 50]
  Gear.getChowField
  Gear.getRefinement
  Gear.getCycleAPI
  Gear.getChowModelAPI
  Gear.getCarrierAPI
  Gear.getChowPointAPI
  Gear.getFlatAPI
  Gear.getQPFlatAPI
  Gear.getProjChowAPI
  Gear.getChargeAPI
  Gear.getChargeRRAPI
  Gear.getChargeIsoAPI
  Gear.getGComparison
  Gear.getRRPushAPI
  Gear.getRRFlatAPI
  Gear.getRootGeoAPI
  Gear.getGRootAPI
  Gear.getGBasic
  Gear.getGPushAPI
  Gear.getCapAPI

variable {k} [Gear k] {X Y Z W : Space k}

lemma point_rr : rrClass (pt k) = ptClass k := by
  have hg : rrClass (pt k) ∈ grade (pt k) 0 := by
    rw [← ptDeg_spec (rrClass (pt k))]
    exact Submodule.smul_mem _ _ (ptClass_grade k)
  symm
  rw [ptClass,← Cy.classMap_gen, ← G.rr_realize,G.realize_gen,
    ← G.proj_rr,G.cl_iso _ (pointSheaf_iso reduced_base (basePt k) (fun y => (eq_basePt y).ge)).some,
    iDim_pt]
  exact (CycleAPI.split _).proj_self hg

variable [QP X] [QP Y]

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k] [Gear k] in
lemma flat_pt (X : Space k) [QP X] : Flat (toPt X) :=
  flat_base X

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k] [Gear k] [QP X] in
lemma flat_fst : Flat (prod.fst : X ×ₛ Y ⟶ X) :=
  (flat_pt Y).base (prod.isPullback X Y).flip

lemma pull_unit {f : Y ⟶ X} (hf : Flat f) :
    G.pull f Set.univ _ (coherentUnit X) = coherentUnit Y := by
  rw [coherentUnit,G.pull_cl hf (Set.subset_univ _)]
  · rfl
  · exact (QC.Line.one X).isLine.isBundle.isFinite.cohOn

lemma pair_pull
    {i : Z ⟶ X} {s : Set X.Pt} (hi : ClosedImm i) (e : Set.range (ptMap i) = s)
    (P : WK s) (ξ : G.all Z) (w : G.push i _ s ξ = WK.gclass P)
    {f : Y ⟶ X} {j : W ⟶ Y} {g : W ⟶ Z}
    (hf : Flat f) (q : IsPullback g j i f) [QP Z] [QP W] :
    (charge i s P).act q (rrClass Y) = G.rr W (G.pull g _ _ ξ) := by
  subst s
  rw [← Op.base_eval, charge_base hi.carries]
  refine ChargeRRAPI.charge_rr (hi.base q) q.flip.range_ptMap _ _ _ ?_
  rw [← G.pull_push (t := Set.range (ptMap i)) q (hi.bproper.proper) hf (fun x _ => ⟨x,rfl⟩) (Set.Subset.refl _)
      (Set.subset_univ _) (by rw [← q.flip.range_ptMap]; exact fun x _ => ⟨x,rfl⟩) ξ, w,
    WK.gclass_eq,WK.cap_pull hf Set.Subset.rfl (Set.subset_univ _) Set.Subset.rfl _
      Set.inter_subset_left, pull_unit hf]

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k] [Gear k] [QP X] in
lemma vary_left (i : Z ⟶ X) (Y : Space k) :
    IsPullback prod.fst (prod.map i (𝟙 Y)) i prod.fst :=
  .of_bot (prod.isPullback Z Y) rfl (prod.isPullback X Y)

lemma left_eval [QP Z] {i : Z ⟶ X} (α : Op i) (x : CH X) (y : CH Y) :
    chProd (prod.isPullback Z Y) (α.eval x) y =
      α.act (vary_left i Y) (chProd (prod.isPullback X Y) x y) := by
  rw [← chProd_flip (prod.isPullback Z Y), ← chProd_flip (prod.isPullback X Y)]
  exact chProd_eval (prod.isPullback X Y).flip (prod.isPullback Z Y).flip (vary_left i Y) rfl _ _ _

/-- Exterior product compatibility for structure sheaves. -/
def Boxes (X Y : Space k) [QP X] [QP Y] : Prop :=
  rrClass (X ×ₛ Y) = chProd (prod.isPullback X Y) (rrClass X) (rrClass Y)

lemma Boxes.etale [QP Z] (H : Boxes X Y) {i : Z ⟶ X} (hi : Etale i) : Boxes Z Y := by
  have a {X' Z' : Space k} [QP X'] [QP Z'] {i : Z' ⟶ X'} (hi : Etale i) :
      rrClass Z' = (flatOp i).eval (rrClass X') := by
    rw [rrClass, rrClass, ← G.rr_pull_etale (ringChar k) hi, pull_unit hi.bsmooth.flat.flat]
  have q := vary_left i Y
  unfold Boxes at *
  rw [a hi, left_eval, a (hi.base q), H, flatOp_act hi.bsmooth.flat]

lemma Boxes.closed [QP Z] (H : Boxes X Y) (hs : Smooth (toPt X))
    {i : Z ⟶ X} (hi : ClosedImm i) (ξ : G.all Z) :
    G.rr (Z ×ₛ Y) (G.pull prod.fst _ _ ξ) =
      chProd (prod.isPullback Z Y) (G.rr Z ξ) (rrClass Y) := by
  obtain ⟨P,hP⟩ := (Gear.RR.smooth hs (Set.range (ptMap i))).1.2 (G.push i _ _ ξ)
  have base : (charge i _ P).eval (rrClass X) = G.rr Z ξ :=
    ChargeRRAPI.charge_rr hi rfl _ _ _ hP.symm
  unfold Boxes at H
  rw [← base,left_eval,← H,pair_pull hi rfl P ξ hP.symm flat_fst]

end CrossProof
end ChowRat
end OAI.NumberTheory.Langlands.AG
