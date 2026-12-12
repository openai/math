import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Matrix.Order
import OAI.Geometry.ExoticSphere.ApertureAlgebra.Rescaling

/-!
Sewing adjacent height intervals gives the marked skein module an associative product with the empty
filling as unit. Closure glues on two caps and forgets the phase, sending the unit to the vacuum and
the paired filling to the cap class.
-/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function Cap
open OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG Skein.SeparatingCut
open ParallelCore Skein.Retiming Skein.Sector
open Skein.RelativeFilling Skein.RelativeFilling.Presentation Skein.RelativeFilling.FreeModule
open Skein.AnnularTrace
open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open WesternCollar
open SlotChart (End)
open SlotChart.End
noncomputable section
namespace ApertureAlgebra.Stacking
variable (G : DiagramOperations)
local notation "V" => SlotFraming.PieceInclusion.cut (preservesIdentity G)

local notation "B" => PhasedLink.empty (SlotFraming.PieceInclusion.cut (preservesIdentity G))

open Skein.Sector.Region Rectangle

abbrev fitInterval {i j : Height} (p : i < j) :=
  (HeightChange.ofCompatible (PhasedLink.equivalentCuts (D := B) (E := B) Fixed.zero_lt_late p))

abbrev compress {i j : Height} (p : i < j) :
    RegionTransport ((fitInterval G p).reparametrization.move V) (markedRegion G)
      (region G 8 i j) :=
   transport G 8 (fitInterval G p).left (fitInterval G p).right

variable (mid : Height) (h : Fixed.zero < mid) (q : mid < Fixed.late)

def stackFilling (F Y : MarkedFilling G) : MarkedFilling G :=
    glue G 8 h q ((Stacking.compress G q).pushPhased F) ((Stacking.compress G h).pushPhased Y)

def stack : MarkedModule G→ₗ[ℂ] MarkedModule G→ₗ[ℂ] MarkedModule G :=
  ((gluing G 8 h q).sew.compl₁₂ (Stacking.compress G q).linearMap (Stacking.compress G h).linearMap)

end ApertureAlgebra.Stacking

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped _root_.Manifold _root_.Topology Function Cap
open Function Set
open OAI.Algebra.BigradedComplex Skein Skein.SeparatingCut ParallelCore Skein.Retiming Skein.Sector
open Skein.AnnularTrace
open WesternCollar
open SlotChart.End
noncomputable section
namespace ApertureAlgebra.Stacking

variable (G : DiagramOperations) (k : SlotFraming.Incidence.Corridor)
variable {a b c x y z j : Height}
local notation "Ω" => SlotFraming.PieceInclusion.cut (preservesIdentity G)
local notation "R" => Rectangle.region G k
local notation "tag" => PhasedLink.empty (SlotFraming.PieceInclusion.cut (preservesIdentity G))
open Rectangle Skein.Sector.Region Rescaling

lemma sew_rescale (p : a < b) (h : b < c) (d : x < y) (e : y < z) (t : Region.PhasedModule (R a b))
    (v : Region.PhasedModule (R b c)) :
    (gluing G k d e).sew (rescale G k h e v) (rescale G k p d t) =
      (rescale G k (p.trans h) (d.trans e)) ((gluing G k p h).sew v t) := by
 obtain ⟨r, D, B, X⟩ := PhasedLink.triple (D := tag) (E := tag) (B := tag) p h d e
 rw [rescale_eq_transport G k h e B X, rescale_eq_transport G k p d D B,
     rescale_eq_transport G k (p.trans h) (d.trans e) D X]
 exact (RegionTransport.linearMap_sew _ _ _ _ _ _ _).symm

abbrev emptyFilling (_p : a < b) := Region.TrivialBoundary.empty (P := R a b) TrivialBoundary.idle

abbrev emptyClass (p : a < b) := Region.PhasedFilling.cls (Stacking.emptyFilling G k p)

private lemma rescale_emptyClass (u : a < b) (v : x < y) :
    rescale G k u v (emptyClass G k u) = emptyClass G k v := by
 let h := fit (G := G) u v
 let p := Rescaling.transport G k h.left h.right
 change p.linearMap (Stacking.emptyFilling G k u).cls = _
 rw [p.linearMap_cls]
 apply (Region.PhasedFilling.respects _).reparametrization (F := p.pushPhased _)
   (G := Stacking.emptyFilling G k v)
 · refine Filling.Reparametrization.of_agree (by rfl) ?_
   intro x z; rw [show Filling.frame (p.pushPhased (Stacking.emptyFilling G k u)).underlying x = _ from p.pushFilling_frame (Stacking.emptyFilling G k u).underlying x]; exact ContinuousLinearMap.zero_comp _
 intro x _; rfl

lemma sew_empty_left (i : a < b) (q : b < c) (p : Region.PhasedModule (R a b)) :
    (gluing G k i q).sew (emptyClass G k q) p = rescale G k i (i.trans q) p := by
 rw [rescale_eq_extend G k (le_refl a) q.le _ (i.trans q)]
 let u := gluing G k i q; let v := Rectangle.inclusion G k (le_refl a) q.le
 refine DFunLike.congr_fun (Region.PhasedModule.linear_ext (u := u.sew (emptyClass G k q))
     (v := v.includePhased) ?_) p
 intro F; rw [SlotFraming.PieceInclusion.Inclusion.includePhased_class]
 refine (u.sew_cls ..).trans (PhasedSupport.AgreeOnRegion.cls_eq ⟨?_, ?_⟩)
 · exact (List.append_nil F.slots).symm
 intro x h; rw [u.cover] at h
 by_cases e : x ∈ (R a b).carrier
 · rw [PhasedSupport.framePhase_glue_right _ _ _ e, PhasedSupport.framePhase_extend _ _ e]
 replace h := h.resolve_right e
 rw [PhasedSupport.framePhase_extend_outside _ _ (u.cover'.1 h)
     (mt (fun p => (R a b).freeRegion_subset p) e), PhasedSupport.framePhase_glue_left _ _ _ h]
 rfl

lemma sew_empty_right (i : a < b) (q : b < c) (p : Region.PhasedModule (R b c)) :
    (gluing G k i q).sew p (emptyClass G k i) = rescale G k q (i.trans q) p := by
 rw [rescale_eq_extend G k i.le (le_refl c) _ (i.trans q)]
 let u := gluing G k i q; let v := Rectangle.inclusion G k i.le (le_refl c)
 refine DFunLike.congr_fun (Region.PhasedModule.linear_ext (u := u.sew.flip (emptyClass G k i))
     (v := v.includePhased) ?_) p
 intro F; rw [SlotFraming.PieceInclusion.Inclusion.includePhased_class]
 refine (u.sew_cls ..).trans (PhasedSupport.AgreeOnRegion.cls_eq ⟨rfl, ?_⟩)
 intro x t; rw [u.cover] at t
 by_cases e : x ∈ (R b c).carrier
 · rw [PhasedSupport.framePhase_glue_left _ _ _ e, PhasedSupport.framePhase_extend _ _ e]
 replace t := t.resolve_left e
 rw [PhasedSupport.framePhase_extend_outside _ _ (u.cover'.2 t)
     (mt (fun p => (R b c).freeRegion_subset p) e), PhasedSupport.framePhase_glue_right _ _ _ t]
 rfl

private lemma glue_assoc_agree (p : a < b) (h : b < c) (e : c < x)
    (A : Region.PhasedFilling (R a b)) (B : Region.PhasedFilling (R b c))
    (C : Region.PhasedFilling (R c x)) :
 PhasedSupport.AgreeOnRegion (glue G k (p.trans h) e C (glue G k p h B A))
   (glue G k p (h.trans e) (glue G k h e C B) A) := by
 let f := gluing G k p h; let g := gluing G k h e; let i := gluing G k (p.trans h) e; let j := gluing G k p (h.trans e)
 constructor
 · exact (List.append_assoc ..).symm
 intro z t
 change PhasedSupport.framePhase z (i.gluePhasedFilling C (f.gluePhasedFilling B A)) =
   PhasedSupport.framePhase z (j.gluePhasedFilling (g.gluePhasedFilling C B) A)
 rw [i.cover] at t; rcases t with t|t
 · rw [PhasedSupport.framePhase_glue_left _ _ _ t, PhasedSupport.framePhase_glue_left _ _ _
       (g.cover'.1 t), PhasedSupport.framePhase_glue_left _ _ _ t]
 rw [PhasedSupport.framePhase_glue_right _ _ _ t]; rw [f.cover] at t; rcases t with t|t
 · rw [PhasedSupport.framePhase_glue_left _ _ _ t, PhasedSupport.framePhase_glue_left _ _ _
       (g.cover'.2 t), PhasedSupport.framePhase_glue_right _ _ _ t]
 rw [PhasedSupport.framePhase_glue_right _ _ _ t, PhasedSupport.framePhase_glue_right _ _ _ t]

lemma sew_assoc (p : a < b) (h : b < c) (e : c < x) (A : Region.PhasedModule (R a b))
    (B : Region.PhasedModule (R b c)) (C : Region.PhasedModule (R c x)) :
 (gluing G k (p.trans h) e).sew C ((gluing G k p h).sew B A) = (gluing G k p (h.trans e)).sew
   ((gluing G k h e).sew C B) A := by
 let f := gluing G k p h; let g := gluing G k h e; let i := gluing G k (p.trans h) e; let j := gluing G k p (h.trans e)
 refine DFunLike.congr_fun (Region.PhasedModule.linear_ext (u := (i.sew C)∘ₗ(f.sew B))
     (v := j.sew (g.sew C B)) ?_) A
 intro F
 refine DFunLike.congr_fun (Region.PhasedModule.linear_ext (u := (i.sew C)∘ₗ(f.sew.flip F.cls))
     (v := (j.sew.flip F.cls) ∘ₗ (g.sew C)) ?_) B
 intro D
 refine DFunLike.congr_fun (Region.PhasedModule.linear_ext (u := i.sew.flip (f.sew D.cls F.cls))
     (v := (j.sew.flip F.cls) ∘ₗ (g.sew.flip D.cls)) ?_) C
 intro I
 have k := (glue_assoc_agree G k p h e F D I).cls_eq
 rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply, Gluing.sew_cls, Gluing.sew_cls, Gluing.sew_cls, Gluing.sew_cls]; exact k

open Skein.Retiming.Fixed (zero_lt_late zero early late start)
variable (mid : Height) (e : Fixed.zero < mid) (w : mid < Fixed.late)

lemma stack_eq_sew_rescale :
    Stacking.stack G mid e w = ((gluing G 8 e w).sew.compl₁₂ (rescale G 8 Fixed.zero_lt_late w)
        (rescale G 8 Fixed.zero_lt_late e)) := rfl

abbrev toMarkedModule (G : DiagramOperations) (p : a < b) := rescale G 8 p Fixed.zero_lt_late

lemma stack_toMarkedModule (r : a < b) (v : b < c) (A : Region.PhasedModule (region G 8 a b))
    (B : Region.PhasedModule (region G 8 b c)) :
 Stacking.stack G mid e w (toMarkedModule G v B) (toMarkedModule G r A) = toMarkedModule G
   (r.trans v) ((gluing G 8 r v).sew B A) := by
 rw [stack_eq_sew_rescale]
 change (gluing G 8 e w).sew ((rescale G 8 Fixed.zero_lt_late w∘ₗ toMarkedModule G v) B)
   ((rescale G 8 Fixed.zero_lt_late e∘ₗ toMarkedModule G r) A) = _
 unfold toMarkedModule; rw [Rescaling.rescale_comp G 8 v Fixed.zero_lt_late w, Rescaling.rescale_comp G 8 r Fixed.zero_lt_late e, sew_rescale]

lemma empty_stack (x : MarkedModule G) :
    Stacking.stack G mid e w (MarkedSlab.empty G).cls x = x := by
 obtain ⟨x, rfl⟩ := (show Surjective (toMarkedModule G e) from (rescale_bijective ..).2) x
 let E := Stacking.stack G mid e w

 let B := emptyClass G 8 w
 exact (congrArg (fun m => E m (toMarkedModule G e x))
     (rescale_emptyClass G 8 w Fixed.zero_lt_late).symm).trans
   ((stack_toMarkedModule G mid e w e w x B).trans
    ((congrArg (toMarkedModule G (e.trans w)) (sew_empty_left G 8 e w x)).trans (DFunLike.congr_fun (Rescaling.rescale_comp G 8 e (e.trans w) Fixed.zero_lt_late) x)))

lemma stack_empty (x : MarkedModule G) :
    Stacking.stack G mid e w x (MarkedSlab.empty G).cls = x := by
 obtain ⟨x, rfl⟩ := (show Surjective (toMarkedModule G w) from (rescale_bijective ..).2) x
 let E := Stacking.stack G mid e w
 let B := emptyClass G 8 e
 exact (congrArg (fun m => E (toMarkedModule G w x) m)
     (rescale_emptyClass G 8 e Fixed.zero_lt_late).symm).trans
   ((stack_toMarkedModule G mid e w e w B x).trans
    ((congrArg (toMarkedModule G (e.trans w)) (sew_empty_right G 8 e w x)).trans (DFunLike.congr_fun (Rescaling.rescale_comp G 8 w (e.trans w) Fixed.zero_lt_late) x)))

lemma stack_assoc (A B C : MarkedModule G) :
    Stacking.stack G mid e w A (Stacking.stack G mid e w B C) = Stacking.stack G mid e w
      (Stacking.stack G mid e w A B) C := by
 obtain ⟨c, rfl⟩ :=
   (show Surjective (toMarkedModule G Fixed.start_lt_early) from (rescale_bijective ..).2) C
 obtain ⟨b, rfl⟩ :=
   (show Surjective (toMarkedModule G Fixed.early_lt_zero) from (rescale_bijective ..).2) B
 obtain ⟨a, rfl⟩ :=
   (show Surjective (toMarkedModule G Fixed.zero_lt_late) from (rescale_bijective ..).2) A
 rw [stack_toMarkedModule, stack_toMarkedModule, stack_toMarkedModule, stack_toMarkedModule,
     sew_assoc G 8 Fixed.start_lt_early Fixed.early_lt_zero Fixed.zero_lt_late]

end ApertureAlgebra.Stacking

namespace ApertureAlgebra.MarkedModule

open Skein.Sector.Region Stacking

def midpoint : Height := ⟨1/4, by norm_num [levels]⟩

lemma zero_lt_midpoint : Fixed.zero < midpoint := by change (0 : ℝ) < 1/4; norm_num

lemma midpoint_lt_end : midpoint < Fixed.late := by change (1/4 : ℝ) < 1/2; norm_num

variable {G : DiagramOperations}

scoped instance (G : DiagramOperations) : Ring (MarkedModule G) :=
 { (inferInstance : AddCommGroup (MarkedModule G)) with
     one := (MarkedSlab.empty G).cls
     mul x y := Stacking.stack G midpoint zero_lt_midpoint midpoint_lt_end x y
     mul_zero x := (Stacking.stack G midpoint zero_lt_midpoint midpoint_lt_end x).map_zero
     zero_mul x := (Stacking.stack G midpoint zero_lt_midpoint midpoint_lt_end).flip x |>.map_zero
     left_distrib x y z := (Stacking.stack G midpoint zero_lt_midpoint midpoint_lt_end x).map_add y z
     right_distrib x y z := ((Stacking.stack G midpoint zero_lt_midpoint midpoint_lt_end).flip z).map_add x y
     one_mul x := Stacking.empty_stack G midpoint zero_lt_midpoint midpoint_lt_end x
     mul_one x := Stacking.stack_empty G midpoint zero_lt_midpoint midpoint_lt_end x
     mul_assoc x y z := (Stacking.stack_assoc G midpoint zero_lt_midpoint midpoint_lt_end x y z).symm }

scoped instance (G : DiagramOperations) : Algebra ℂ (MarkedModule G) := Algebra.ofModule
  (fun a x y => (map_smul ((Stacking.stack G midpoint zero_lt_midpoint midpoint_lt_end).flip y) a x))
  (fun a x y => map_smul (Stacking.stack G midpoint zero_lt_midpoint midpoint_lt_end x) a y)

end ApertureAlgebra.MarkedModule

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped Function Polynomial Cap
open Function Set
open OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG Skein.SeparatingCut
open ParallelCore Skein.Retiming Skein.Sector
open Skein.AnnularTrace
open WesternCollar
open SlotChart (End)
open SlotChart.End
open Skein.RelativeFilling Skein.RelativeFilling.Presentation Skein.RelativeFilling.FreeModule
noncomputable section
namespace ApertureAlgebra.Closure
open MarkedModule PunctureHolonomy
open scoped MarkedModule
variable (G : DiagramOperations)
local notation "J" => InsetTube.band
local notation "S" => SlotFraming.PieceInclusion.cut (preservesIdentity G)
local notation "Y*" => LasagnaModule.ModuleOf (Ambient.orientation S) (Ambient.ballData S)

def glueCaps (x : MarkedSlab.SlabFilling G) : PhasedClosedFilling (S) :=
  (((J).above S).glue x).glue ((J).below S)

abbrev closedFilling (G : DiagramOperations) (x : MarkedSlab.SlabFilling G) :=
  (recordEquiv (SlotFraming.PieceInclusion.cut (preservesIdentity G))).symm (glueCaps G x).rep

def toSlab : MarkedModule G →ₗ[ℂ] PhasedModule ((J).α S) ((J).β S) :=
  SlotFraming.PieceInclusion.intoBand (markedRegion G) (SlotFraming.PieceInclusion.slotInclusion
      (preservesIdentity G) 8)

def close : MarkedModule G →ₗ[ℂ] Y* :=
  ((ordinaryEquiv S).symm.toLinearMap.comp PhasedModule.forget).comp
   ((gluePhased.flip ((J).below S).cls) ∘ₗ ((gluePhased ((J).above S).cls) ∘ₗ toSlab G))

private lemma record_closedFilling (x : MarkedSlab.SlabFilling G) :
    record (Closure.closedFilling G x) = (glueCaps G x).rep :=
 (recordEquiv (SlotFraming.PieceInclusion.cut (preservesIdentity G))).apply_symm_apply
   (glueCaps G x).rep

lemma close_eq_cls {x : MarkedModule G} (y : MarkedSlab.SlabFilling G) (h : toSlab G x = y.cls) :
    close G x = LasagnaModule.mk (Closure.closedFilling G y) := by
 apply (ordinaryEquiv S).injective
 unfold close; rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h, gluePhased_cls, LinearMap.flip_apply, gluePhased_cls, ordinaryEquiv_mk, record_closedFilling, PhasedModule.forget_cls]; exact (ordinaryEquiv S).apply_symm_apply _

variable {G} {C : CoreRepresentation} (R : SlotFraming.SlotComparison (preservesIdentity G) C 8)
variable {M : BarData} (g : ChainRealization (MarkedSlab.gradingRule G) M)

variable (G) in
lemma capPair_eq_close (t : Manifold.Gluing.ClosedBand) (p : Bool→ Manifold.Gluing.Half) (h) :
  LasagnaModule.mk (InsetTube.capPair Orientation.induced (H := ballOperations G) t p h) =
    close G (Region.PhasedFilling.cls (MarkedSlab.paired G)) := by
 rw [close_eq_cls G (SlotFraming.MarkedTube.markedCylinder (preservesIdentity G))
     ((MarkedSlab.extend_cls (MarkedSlab.paired G)).trans (MarkedSlab.extend_paired_cls G))]
 exact (InsetTube.capPair_eq_marked Orientation.induced (preservesIdentity G) t p h).trans
   (congrArg LasagnaModule.mk ((recordEquiv (S)).injective
       ((SlotFraming.MarkedTube.torusMark (preservesIdentity G)).eq_glued_action _ |>.trans
         (record_closedFilling G _).symm)))

variable (G) in
lemma vacuum_eq_close_one : ApertureAlgebra.vacuum G = close G 1 := by
 change Diagram.vacuum (S).orientation (S).ballData = close G (Region.PhasedFilling.cls
     (MarkedSlab.empty G))
 rw [close_eq_cls G ((J).betweenVacuum S) (show _ = _ from (MarkedSlab.extend_cls
         (MarkedSlab.empty G)).trans (MarkedSlab.extend_empty_cls G))]
 rw [vacuum_mk (S)]
 apply congrArg; apply (recordEquiv S).injective
 rw [recordEquiv_apply, recordEquiv_apply, emptyFilling_eq, record_closedFilling]
 let y : PhasedFilling ((J).α S) (PhasedBoundary.high S) :=
   SeparatingCut.vacuum rfl rfl (((J).early S).lt_hi)
 have e : ((J).above S).glue ((J).betweenVacuum S) = y := vacuum_join ..
 have h : PhasedFilling.rep (y.glue ((J).below S)) = _ :=
   congrArg PhasedFilling.rep (vacuum_join (a := (S).lo) (b := ((J).early S).face)
       (c := (S).hi) rfl rfl ((J).early S).lo_lt rfl ((J).early S).lt_hi)
 exact ((congrArg (fun x => PhasedFilling.rep (x.glue ((J).below S))) e).trans h).symm

end ApertureAlgebra.Closure

end

end OAI.Geometry.ExoticSphere
