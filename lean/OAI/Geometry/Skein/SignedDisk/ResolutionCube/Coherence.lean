import OAI.Geometry.Skein.SignedDisk.ResolutionCube.Labels

/-!
The two products on complexes admit natural associators, unitors and interchange compatible with
reduction.
-/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open _root_.OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

variable {a b c d g h i j k : BoundaryDegree} {t : Base}

section
local notation "Routes" => ExtensionSquare (FullEmbedding.box (webWorlds Base.formal a b) (webWorlds Base.formal b c)) (webWorlds Base.special a c)
local notation "Source" => ((ExtensionSquare.comp (ExtensionSquare.box reductionOp reductionOp) (stackOp Base.special)) : Routes)
local notation "Target" => ((ExtensionSquare.comp (stackOp Base.formal) reductionOp) : Routes)

private def reduceStackBasis : NatIso (Source).sourceFunctor (Target).sourceFunctor := by
  refine ((matrixGenerators .formal a b).box (matrixGenerators .formal b c)).layoutOfGenerators
    (fun _ => ChainIso.refl _ _) ?_
  intro p q f ok
  change unit _ _ ⊚₀ _ = _ ⊚₀ unit _ _
  rw [left, right]
  rcases ok with ⟨_, _, node1, node2, rfl⟩
  rcases node1 with ⟨_, _, h₁, rfl⟩
  rcases node2 with ⟨_, _, h₂, rfl⟩
  rw [map_compFunctor, map_tensorMap, map_compFunctor]
  rw [reduceBase_matrixClass, reduceBase_matrixClass, stackBase_matrixClass, stackBase_matrixClass,
      reduceBase_matrixClass]

def reduceStack (u₁ : WebComplexes .formal a b) (u₂ : WebComplexes .formal b c) :
    ChainIso (WebComplexes .special a c) (ResolutionCube.stack (ResolutionCube.reduce u₁)
        (ResolutionCube.reduce u₂)) (ResolutionCube.reduce (ResolutionCube.stack u₁ u₂)) :=
  (ExtensionSquare.lift Source Target (reduceStackBasis)).atObj (u₁, u₂)

variable {u₁ v₁ : WebComplexes .formal a b} {u₂ v₂ : WebComplexes .formal b c}
  {x₁ : Web a b} {x₂ : Web b c}

lemma reduceStack_nat (f₁ : (WebComplexes .formal a b).homComplex u₁ v₁)
    (f₂ : (WebComplexes .formal b c).homComplex u₂ v₂) :
    (reduceStack v₁ v₂).val ⊚₀ (map (stackFunctor .special) ((map reductionFunctor f₁) ⊗₀
          (map reductionFunctor f₂))) =
      (map reductionFunctor (map (stackFunctor .formal) (f₁ ⊗₀ f₂))) ⊚₀
        (reduceStack u₁ u₂).val := by
  have w := (ExtensionSquare.lift Source Target (reduceStackBasis)).natural (f₁ ⊗₀ f₂)
  rw [map_compFunctor, map_tensorMap, map_compFunctor] at w
  exact w

lemma reduceStack_foot (f₁ : (WebComplexes .formal a b).homComplex (webObject .formal x₁) u₁)
    (f₂ : (WebComplexes .formal b c).homComplex (webObject .formal x₂) u₂) :
    (reduceStack u₁ u₂).val ⊚₀ (stackWebIso (reductionWebIso f₁) (reductionWebIso f₂)) =
      (reductionWebIso (stackWebIso f₁ f₂)) := by
  have w := ExtensionSquare.lift_compare Source Target (reduceStackBasis) (x := (x₁, x₂)) (f₁ ⊗₀ f₂)
  rw [ExtensionSquare.compare_then, ExtensionSquare.compare_box, ExtensionSquare.compare_then] at w
  change _ = _ ⊚₀ map _ (unit _ _) at w
  rw [map_unit, right] at w
  exact w

end

variable (l : i = a+c) (r : j = b+d)
local notation "Routes" => ExtensionSquare (FullEmbedding.box (webWorlds Base.formal a b) (webWorlds Base.formal c d)) (webWorlds Base.special i j)
local notation "Source" => ((ExtensionSquare.comp (ExtensionSquare.box reductionOp reductionOp) (sideOp l r Base.special)) : Routes)
local notation "Target" => ((ExtensionSquare.comp (sideOp l r Base.formal) reductionOp) : Routes)

private def reduceSideBasis : NatIso (Source).sourceFunctor (Target).sourceFunctor := by
  refine ((matrixGenerators .formal a b).box (matrixGenerators .formal c d)).layoutOfGenerators
    (fun _ => ChainIso.refl _ _) ?_
  intro p q f ok
  change unit _ _ ⊚₀ _ = _ ⊚₀ unit _ _
  rw [left, right]
  rcases ok with ⟨_, _, node1, node2, rfl⟩
  rcases node1 with ⟨_, _, h₁, rfl⟩
  rcases node2 with ⟨_, _, h₂, rfl⟩
  rw [map_compFunctor, map_tensorMap, map_compFunctor]
  rw [reduceBase_matrixClass, reduceBase_matrixClass, sideBase_matrixClass, sideBase_matrixClass,
      reduceBase_matrixClass]

def reduceSide (u₁ : WebComplexes .formal a b) (u₂ : WebComplexes .formal c d) :
    ChainIso (WebComplexes .special i j) (juxtapose l r (ResolutionCube.reduce u₁)
        (ResolutionCube.reduce u₂)) (ResolutionCube.reduce (juxtapose l r u₁ u₂)) :=
  (ExtensionSquare.lift Source Target (reduceSideBasis l r)).atObj (u₁, u₂)

variable {u₁ v₁ : WebComplexes .formal a b} {u₂ v₂ : WebComplexes .formal c d}
  {x₁ : Web a b} {x₂ : Web c d}

lemma reduceSide_nat (f₁ : (WebComplexes .formal a b).homComplex u₁ v₁)
    (f₂ : (WebComplexes .formal c d).homComplex u₂ v₂) :
    (reduceSide l r v₁ v₂).val ⊚₀ (map (sideFunctor l r .special) ((map reductionFunctor f₁) ⊗₀
          (map reductionFunctor f₂))) =
      (map reductionFunctor (map (sideFunctor l r .formal) (f₁ ⊗₀ f₂))) ⊚₀
        (reduceSide l r u₁ u₂).val := by
  have w := (ExtensionSquare.lift Source Target (reduceSideBasis l r)).natural (f₁ ⊗₀ f₂)
  rw [map_compFunctor, map_tensorMap, map_compFunctor] at w
  exact w

lemma reduceSide_foot (f₁ : (WebComplexes .formal a b).homComplex (webObject .formal x₁) u₁)
    (f₂ : (WebComplexes .formal c d).homComplex (webObject .formal x₂) u₂) :
    (reduceSide l r u₁ u₂).val ⊚₀ (sideWebIso l r (reductionWebIso f₁) (reductionWebIso f₂)) =
      (reductionWebIso (sideWebIso l r f₁ f₂)) := by
  have w :=
    ExtensionSquare.lift_compare Source Target (reduceSideBasis l r) (x := (x₁, x₂)) (f₁ ⊗₀ f₂)
  rw [ExtensionSquare.compare_then, ExtensionSquare.compare_box, ExtensionSquare.compare_then] at w
  change _ = _ ⊚₀ map _ (unit _ _) at w
  rw [map_unit, right] at w
  exact w

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open _root_.OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

variable {a b c d g h i j k : BoundaryDegree} {t : Base}

variable (l : i = a+d) (m : k = b+g) (r : j = c+h)
local notation "Routes" => ExtensionSquare (FullEmbedding.box (FullEmbedding.box (webWorlds t a b) (webWorlds t b c)) (FullEmbedding.box (webWorlds t d g)
    (webWorlds t g h))) (webWorlds t i j)
local notation "Source" => ((ExtensionSquare.comp (ExtensionSquare.box (stackOp t) (stackOp t)) (sideOp l r t)) : Routes)
local notation "Target" => ((ExtensionSquare.comp (ExtensionSquare.exchange (webWorlds t a b) (webWorlds t b c) (webWorlds t d g) (webWorlds t g h))
    (ExtensionSquare.comp (ExtensionSquare.box (sideOp l m t) (sideOp m r t)) (stackOp t))) : Routes)

private def interchangeBasis : NatIso (Source).sourceFunctor (Target).sourceFunctor := by
  refine (((matrixGenerators t a b).box (matrixGenerators t b c)).box
      ((matrixGenerators t d g).box (matrixGenerators t g h))).layoutOfGenerators
    (fun p => webLayout t
      (WebSector.interchange l m r p.1.1 p.1.2 p.2.1 p.2.2)) ?_
  intro p q f ok
  rw [webLayout_val, webLayout_val]
  rcases ok with ⟨_, _, node12, node34, rfl⟩
  rcases node12 with ⟨_, _, node1, node2, rfl⟩
  rcases node1 with ⟨_, _, h₁, rfl⟩
  rcases node2 with ⟨_, _, h₂, rfl⟩
  rcases node34 with ⟨_, _, node3, node4, rfl⟩
  rcases node3 with ⟨_, _, h₃, rfl⟩
  rcases node4 with ⟨_, _, h₄, rfl⟩
  have hb := matrixClass_gr (t := t) h₂
  have hc := matrixClass_gr (t := t) h₃
  rw [map_compFunctor, map_tensorMap, map_compFunctor, map_interchange hb hc, map_smul,
      map_compFunctor, map_tensorMap, interchange_qDegree, one_smul]
  rw [stackBase_matrixClass, stackBase_matrixClass, sideBase_matrixClass, sideBase_matrixClass,
      sideBase_matrixClass, stackBase_matrixClass, matrixClass_mul, matrixClass_mul]
  exact matrixClass_congr _ _ (by omega) (WebSector.interchange_nat l m r ..)

def interchange (u₁ : WebComplexes t a b) (u₂ : WebComplexes t b c) (u₃ : WebComplexes t d g)
    (u₄ : WebComplexes t g h) :
    ChainIso (WebComplexes t i j) (juxtapose l r (ResolutionCube.stack u₁ u₂)
        (ResolutionCube.stack u₃ u₄)) (ResolutionCube.stack (juxtapose l m u₁ u₃)
        (juxtapose m r u₂ u₄)) :=
  (ExtensionSquare.lift Source Target (interchangeBasis l m r)).atObj ((u₁, u₂), (u₃, u₄))

variable {u₁ v₁ : WebComplexes t a b} {u₂ v₂ : WebComplexes t b c} {u₃ v₃ : WebComplexes t d g}
  {u₄ v₄ : WebComplexes t g h}
  {x₁ : Web a b} {x₂ : Web b c} {x₃ : Web d g} {x₄ : Web g h}

lemma interchange_nat (f₁ : (WebComplexes t a b).homComplex u₁ v₁)
    (f₂ : (WebComplexes t b c).homComplex u₂ v₂) (f₃ : (WebComplexes t d g).homComplex u₃ v₃) (f₄ :
    (WebComplexes t g h).homComplex u₄ v₄)
    {p q} (hb : Homogeneous p f₂) (hc : Homogeneous q f₃) :
    (ResolutionCube.interchange l m r v₁ v₂ v₃ v₄).val ⊚₀ (map (sideFunctor l r t)
        ((map (stackFunctor t) (f₁ ⊗₀ f₂)) ⊗₀ (map (stackFunctor t) (f₃ ⊗₀ f₄)))) =
      koszulSign p q • ((map (stackFunctor t) ((map (sideFunctor l m t) (f₁ ⊗₀ f₃)) ⊗₀
              (map (sideFunctor m r t) (f₂ ⊗₀ f₄)))) ⊚₀
          (ResolutionCube.interchange l m r u₁ u₂ u₃ u₄).val) := by
  have w :=
    (ExtensionSquare.lift Source Target (interchangeBasis l m r)).natural ((f₁ ⊗₀ f₂) ⊗₀ (f₃ ⊗₀ f₄))
  rw [map_compFunctor, map_tensorMap, map_compFunctor, map_interchange hb hc, map_smul,
      map_compFunctor, map_tensorMap, smul_mul] at w
  exact w

lemma interchange_foot (f₁ : (WebComplexes t a b).homComplex (webObject t x₁) u₁)
    (f₂ : (WebComplexes t b c).homComplex (webObject t x₂) u₂) (f₃ : (WebComplexes t d g).homComplex
    (webObject t x₃) u₃) (f₄ : (WebComplexes t g h).homComplex (webObject t x₄) u₄)
    {p q} (hb : Homogeneous p f₂) (hc : Homogeneous q f₃) :
    (ResolutionCube.interchange l m r u₁ u₂ u₃ u₄).val ⊚₀ (sideWebIso l r (stackWebIso f₁ f₂)
        (stackWebIso f₃ f₄)) =
      koszulSign p q • ((stackWebIso (sideWebIso l m f₁ f₃) (sideWebIso m r f₂ f₄)) ⊚₀
          (label t (WebSector.interchange l m r x₁ x₂ x₃ x₄)).val) := by
  have w :=
    ExtensionSquare.lift_compare Source Target (interchangeBasis l m r) (x := ((x₁, x₂), (x₃, x₄)))
      ((f₁ ⊗₀ f₂) ⊗₀ (f₃ ⊗₀ f₄))
  rw [ExtensionSquare.compare_then, ExtensionSquare.compare_box, ExtensionSquare.compare_then,
      ExtensionSquare.compare_exchange, map_interchange hb hc, map_smul,
      ExtensionSquare.compare_then, ExtensionSquare.compare_box, smul_mul] at w
  exact w

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open _root_.OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

variable {a b c d g h i j k : BoundaryDegree} {t : Base}

section
local notation "Routes" => ExtensionSquare (FullEmbedding.box (FullEmbedding.box (webWorlds t a b) (webWorlds t b c)) (webWorlds t c d)) (webWorlds t a d)
local notation "Source" => ((ExtensionSquare.comp (ExtensionSquare.box (stackOp t) (ExtensionSquare.identity (webWorlds t c d))) (stackOp t)) : Routes)
local notation "Target" => ((ExtensionSquare.comp (ExtensionSquare.reassoc (webWorlds t a b) (webWorlds t b c) (webWorlds t c d)) (ExtensionSquare.comp
    (ExtensionSquare.box (ExtensionSquare.identity (webWorlds t a b)) (stackOp t)) (stackOp t))) : Routes)

private def stackAssocBasis : NatIso (Source).sourceFunctor (Target).sourceFunctor := by
  refine (((matrixGenerators t a b).box (matrixGenerators t b c)).box
      (matrixGenerators t c d)).layoutOfGenerators (fun p => webLayout t
      (WebSector.stackAssoc p.1.1 p.1.2 p.2)) ?_
  intro p q f ok
  rw [webLayout_val, webLayout_val]
  rcases ok with ⟨_, _, node12, node3, rfl⟩
  rcases node12 with ⟨_, _, node1, node2, rfl⟩
  rcases node1 with ⟨_, _, h₁, rfl⟩
  rcases node2 with ⟨_, _, h₂, rfl⟩
  rcases node3 with ⟨_, _, h₃, rfl⟩
  rw [map_compFunctor, map_tensorMap, map_ident, map_compFunctor, map_associator, map_compFunctor,
      map_tensorMap, map_ident]
  rw [stackBase_matrixClass, stackBase_matrixClass, stackBase_matrixClass, stackBase_matrixClass,
      matrixClass_mul, matrixClass_mul]
  exact matrixClass_congr _ _ (by omega) (WebSector.stackAssoc_nat ..)

def stackAssoc (u₁ : WebComplexes t a b) (u₂ : WebComplexes t b c) (u₃ : WebComplexes t c d) :
    ChainIso (WebComplexes t a d) (ResolutionCube.stack (ResolutionCube.stack u₁ u₂) u₃)
      (ResolutionCube.stack u₁ (ResolutionCube.stack u₂ u₃)) :=
  (ExtensionSquare.lift Source Target (stackAssocBasis)).atObj ((u₁, u₂), u₃)

variable {u₁ v₁ : WebComplexes t a b} {u₂ v₂ : WebComplexes t b c} {u₃ v₃ : WebComplexes t c d}
  {x₁ : Web a b} {x₂ : Web b c} {x₃ : Web c d}

lemma stackAssoc_nat (f₁ : (WebComplexes t a b).homComplex u₁ v₁)
    (f₂ : (WebComplexes t b c).homComplex u₂ v₂) (f₃ : (WebComplexes t c d).homComplex u₃ v₃) :
    (ResolutionCube.stackAssoc v₁ v₂ v₃).val ⊚₀ (map (stackFunctor t)
        ((map (stackFunctor t) (f₁ ⊗₀ f₂)) ⊗₀ f₃)) =
      (map (stackFunctor t) (f₁ ⊗₀ (map (stackFunctor t) (f₂ ⊗₀ f₃)))) ⊚₀
        (ResolutionCube.stackAssoc u₁ u₂ u₃).val := by
  have w := (ExtensionSquare.lift Source Target (stackAssocBasis)).natural ((f₁ ⊗₀ f₂) ⊗₀ f₃)
  rw [map_compFunctor, map_tensorMap, map_ident, map_compFunctor, map_associator, map_compFunctor,
      map_tensorMap, map_ident] at w
  exact w

lemma stackAssoc_foot (f₁ : (WebComplexes t a b).homComplex (webObject t x₁) u₁)
    (f₂ : (WebComplexes t b c).homComplex (webObject t x₂) u₂) (f₃ : (WebComplexes t c d).homComplex
    (webObject t x₃) u₃) :
    (ResolutionCube.stackAssoc u₁ u₂ u₃).val ⊚₀ (stackWebIso (stackWebIso f₁ f₂) f₃) =
      (stackWebIso f₁ (stackWebIso f₂ f₃)) ⊚₀ (label t (WebSector.stackAssoc x₁ x₂ x₃)).val := by
  have w :=
    ExtensionSquare.lift_compare Source Target (stackAssocBasis) (x := ((x₁, x₂), x₃))
      ((f₁ ⊗₀ f₂) ⊗₀ f₃)
  rw [ExtensionSquare.compare_then, ExtensionSquare.compare_box, ExtensionSquare.compare_identity,
      ExtensionSquare.compare_then, ExtensionSquare.compare_reassoc, map_associator,
      ExtensionSquare.compare_then, ExtensionSquare.compare_box, ExtensionSquare.compare_identity] at w
  exact w

end

variable (l : TripleSum a c g i) (r : TripleSum b d h j)
local notation "Routes" => ExtensionSquare (FullEmbedding.box (FullEmbedding.box (webWorlds t a b) (webWorlds t c d)) (webWorlds t g h)) (webWorlds t i j)
local notation "Source" => ((ExtensionSquare.comp (ExtensionSquare.box (sideOp l.ab r.ab t) (ExtensionSquare.identity (webWorlds t g h)))
    (sideOp l.left r.left t)) : Routes)
local notation "Target" => ((ExtensionSquare.comp (ExtensionSquare.reassoc (webWorlds t a b) (webWorlds t c d) (webWorlds t g h)) (ExtensionSquare.comp
    (ExtensionSquare.box (ExtensionSquare.identity (webWorlds t a b)) (sideOp l.bc r.bc t)) (sideOp l.right r.right t))) : Routes)

private def sideAssocBasis : NatIso (Source).sourceFunctor (Target).sourceFunctor := by
  refine (((matrixGenerators t a b).box (matrixGenerators t c d)).box
      (matrixGenerators t g h)).layoutOfGenerators (fun p => webLayout t
      (WebSector.sideAssoc l r p.1.1 p.1.2 p.2)) ?_
  intro p q f ok
  rw [webLayout_val, webLayout_val]
  rcases ok with ⟨_, _, node12, node3, rfl⟩
  rcases node12 with ⟨_, _, node1, node2, rfl⟩
  rcases node1 with ⟨_, _, h₁, rfl⟩
  rcases node2 with ⟨_, _, h₂, rfl⟩
  rcases node3 with ⟨_, _, h₃, rfl⟩
  rw [map_compFunctor, map_tensorMap, map_ident, map_compFunctor, map_associator, map_compFunctor,
      map_tensorMap, map_ident]
  rw [sideBase_matrixClass, sideBase_matrixClass, sideBase_matrixClass, sideBase_matrixClass,
      matrixClass_mul, matrixClass_mul]
  exact matrixClass_congr _ _ (by omega) (WebSector.sideAssoc_nat l r ..)

def sideAssoc (u₁ : WebComplexes t a b) (u₂ : WebComplexes t c d) (u₃ : WebComplexes t g h) :
    ChainIso (WebComplexes t i j) (juxtapose l.left r.left (juxtapose l.ab r.ab u₁ u₂) u₃)
      (juxtapose l.right r.right u₁ (juxtapose l.bc r.bc u₂ u₃)) :=
  (ExtensionSquare.lift Source Target (sideAssocBasis l r)).atObj ((u₁, u₂), u₃)

variable {u₁ v₁ : WebComplexes t a b} {u₂ v₂ : WebComplexes t c d} {u₃ v₃ : WebComplexes t g h}
  {x₁ : Web a b} {x₂ : Web c d} {x₃ : Web g h}

lemma sideAssoc_nat (f₁ : (WebComplexes t a b).homComplex u₁ v₁)
    (f₂ : (WebComplexes t c d).homComplex u₂ v₂) (f₃ : (WebComplexes t g h).homComplex u₃ v₃) :
    (ResolutionCube.sideAssoc l r v₁ v₂ v₃).val ⊚₀ (map (sideFunctor l.left r.left t)
        ((map (sideFunctor l.ab r.ab t) (f₁ ⊗₀ f₂)) ⊗₀ f₃)) =
      (map (sideFunctor l.right r.right t) (f₁ ⊗₀ (map (sideFunctor l.bc r.bc t) (f₂ ⊗₀ f₃)))) ⊚₀
        (ResolutionCube.sideAssoc l r u₁ u₂ u₃).val := by
  have w := (ExtensionSquare.lift Source Target (sideAssocBasis l r)).natural ((f₁ ⊗₀ f₂) ⊗₀ f₃)
  rw [map_compFunctor, map_tensorMap, map_ident, map_compFunctor, map_associator, map_compFunctor,
      map_tensorMap, map_ident] at w
  exact w

lemma sideAssoc_foot (f₁ : (WebComplexes t a b).homComplex (webObject t x₁) u₁)
    (f₂ : (WebComplexes t c d).homComplex (webObject t x₂) u₂) (f₃ : (WebComplexes t g h).homComplex
    (webObject t x₃) u₃) :
    (ResolutionCube.sideAssoc l r u₁ u₂ u₃).val ⊚₀ (sideWebIso l.left r.left
        (sideWebIso l.ab r.ab f₁ f₂) f₃) =
      (sideWebIso l.right r.right f₁ (sideWebIso l.bc r.bc f₂ f₃)) ⊚₀
        (label t (WebSector.sideAssoc l r x₁ x₂ x₃)).val := by
  have w :=
    ExtensionSquare.lift_compare Source Target (sideAssocBasis l r) (x := ((x₁, x₂), x₃))
      ((f₁ ⊗₀ f₂) ⊗₀ f₃)
  rw [ExtensionSquare.compare_then, ExtensionSquare.compare_box, ExtensionSquare.compare_identity,
      ExtensionSquare.compare_then, ExtensionSquare.compare_reassoc, map_associator,
      ExtensionSquare.compare_then, ExtensionSquare.compare_box, ExtensionSquare.compare_identity] at w
  exact w

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open _root_.OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

variable {a b c d g h i j k : BoundaryDegree} {t : Base}

section
local notation "Routes" => ExtensionSquare (webWorlds t a b) (webWorlds t a b)
local notation "Source" => ((ExtensionSquare.comp (ExtensionSquare.insertL (webWorlds t a a) (webWorlds t a b) (through a)) (stackOp t)) : Routes)
local notation "Target" => ((ExtensionSquare.identity (webWorlds t a b)) : Routes)

private def stackLeftBasis : NatIso (Source).sourceFunctor (Target).sourceFunctor := by
  refine (matrixGenerators t a b).layoutOfGenerators (fun p => webLayout t
      (WebSector.stackLeftUnitor p)) ?_
  intro p q f ok
  rw [webLayout_val, webLayout_val]
  rcases ok with ⟨_, _, h₁, rfl⟩
  rw [map_compFunctor, map_fixL (S := WebCategory t a a), map_ident]
  rw [e_matrixClass, stackBase_matrixClass, matrixClass_mul, matrixClass_mul]
  exact matrixClass_congr _ _ (by omega) (WebSector.stackLeftUnitor_nat h₁)

def stackLeftUnitor (u₁ : WebComplexes t a b) :
    ChainIso (WebComplexes t a b) (ResolutionCube.stack (unitComplex t a) u₁) u₁ :=
  (ExtensionSquare.lift Source Target (stackLeftBasis)).atObj u₁

variable {u₁ v₁ : WebComplexes t a b}
  {x₁ : Web a b}

lemma stackLeftUnitor_nat (f₁ : (WebComplexes t a b).homComplex u₁ v₁) :
    (ResolutionCube.stackLeftUnitor v₁).val ⊚₀ (map (stackFunctor t)
        ((unit (WebComplexes t a a) (unitComplex t a)) ⊗₀ f₁)) =
      f₁ ⊚₀ (ResolutionCube.stackLeftUnitor u₁).val := by
  have w := (ExtensionSquare.lift Source Target (stackLeftBasis)).natural f₁
  rw [map_compFunctor, map_fixL, map_ident] at w
  exact w

lemma stackLeftUnitor_foot (f₁ : (WebComplexes t a b).homComplex (webObject t x₁) u₁) :
    (ResolutionCube.stackLeftUnitor u₁).val ⊚₀ (stackWebIso (unit (WebComplexes t a a)
          (unitComplex t a)) f₁) =
      f₁ ⊚₀ (label t (WebSector.stackLeftUnitor x₁)).val := by
  have w := ExtensionSquare.lift_compare Source Target (stackLeftBasis) (x := x₁) f₁
  rw [ExtensionSquare.compare_then, ExtensionSquare.compare_insertL,
      ExtensionSquare.compare_identity] at w
  exact w

end

section
local notation "Routes" => ExtensionSquare (webWorlds t a b) (webWorlds t a b)
local notation "Source" => ((ExtensionSquare.comp (ExtensionSquare.insertR (webWorlds t a b) (webWorlds t b b) (through b)) (stackOp t)) : Routes)
local notation "Target" => ((ExtensionSquare.identity (webWorlds t a b)) : Routes)

private def stackRightBasis : NatIso (Source).sourceFunctor (Target).sourceFunctor := by
  refine (matrixGenerators t a b).layoutOfGenerators (fun p => webLayout t
      (WebSector.stackRightUnitor p)) ?_
  intro p q f ok
  rw [webLayout_val, webLayout_val]
  rcases ok with ⟨_, _, h₁, rfl⟩
  rw [map_compFunctor, map_fixR (S := WebCategory t b b), map_ident]
  rw [e_matrixClass, stackBase_matrixClass, matrixClass_mul, matrixClass_mul]
  exact matrixClass_congr _ _ (by omega) (WebSector.stackRightUnitor_nat h₁)

def stackRightUnitor (u₁ : WebComplexes t a b) :
    ChainIso (WebComplexes t a b) (ResolutionCube.stack u₁ (unitComplex t b)) u₁ :=
  (ExtensionSquare.lift Source Target (stackRightBasis)).atObj u₁

variable {u₁ v₁ : WebComplexes t a b}
  {x₁ : Web a b}

lemma stackRightUnitor_nat (f₁ : (WebComplexes t a b).homComplex u₁ v₁) :
    (ResolutionCube.stackRightUnitor v₁).val ⊚₀ (map (stackFunctor t)
        (f₁ ⊗₀ (unit (WebComplexes t b b) (unitComplex t b)))) =
      f₁ ⊚₀ (ResolutionCube.stackRightUnitor u₁).val := by
  have w := (ExtensionSquare.lift Source Target (stackRightBasis)).natural f₁
  rw [map_compFunctor, map_fixR, map_ident] at w
  exact w

lemma stackRightUnitor_foot (f₁ : (WebComplexes t a b).homComplex (webObject t x₁) u₁) :
    (ResolutionCube.stackRightUnitor u₁).val ⊚₀ (stackWebIso f₁ (unit (WebComplexes t b b)
          (unitComplex t b))) =
      f₁ ⊚₀ (label t (WebSector.stackRightUnitor x₁)).val := by
  have w := ExtensionSquare.lift_compare Source Target (stackRightBasis) (x := x₁) f₁
  rw [ExtensionSquare.compare_then, ExtensionSquare.compare_insertR,
      ExtensionSquare.compare_identity] at w
  exact w

end

section
local notation "Routes" => ExtensionSquare (webWorlds t a b) (webWorlds t a b)
local notation "Source" => ((ExtensionSquare.comp (ExtensionSquare.insertL (webWorlds t 0 0) (webWorlds t a b) (through 0)) (sideOp (zeroAddSymm _) (zeroAddSymm _) t)) : Routes)
local notation "Target" => ((ExtensionSquare.identity (webWorlds t a b)) : Routes)

private def sideLeftBasis : NatIso (Source).sourceFunctor (Target).sourceFunctor := by
  refine (matrixGenerators t a b).layoutOfGenerators (fun p => webLayout t
      (WebSector.sideLeftUnitor p)) ?_
  intro p q f ok
  rw [webLayout_val, webLayout_val]
  rcases ok with ⟨_, _, h₁, rfl⟩
  rw [map_compFunctor, map_fixL (S := WebCategory t 0 0), map_ident]
  rw [e_matrixClass, sideBase_matrixClass, matrixClass_mul, matrixClass_mul]
  exact matrixClass_congr _ _ (by omega) (WebSector.sideLeftUnitor_nat _ ..)

def sideLeftUnitor (u₁ : WebComplexes t a b) :
    ChainIso (WebComplexes t a b) (juxtapose (zeroAddSymm _) (zeroAddSymm _) (unitComplex t 0) u₁)
      u₁ :=
  (ExtensionSquare.lift Source Target (sideLeftBasis)).atObj u₁

variable {u₁ v₁ : WebComplexes t a b}
  {x₁ : Web a b}

lemma sideLeftUnitor_nat (f₁ : (WebComplexes t a b).homComplex u₁ v₁) :
    (ResolutionCube.sideLeftUnitor v₁).val ⊚₀ (map (sideFunctor (zeroAddSymm _) (zeroAddSymm _) t)
        ((unit (WebComplexes t 0 0) (unitComplex t 0)) ⊗₀ f₁)) =
      f₁ ⊚₀ (ResolutionCube.sideLeftUnitor u₁).val := by
  have w := (ExtensionSquare.lift Source Target (sideLeftBasis)).natural f₁
  rw [map_compFunctor, map_fixL, map_ident] at w
  exact w

lemma sideLeftUnitor_foot (f₁ : (WebComplexes t a b).homComplex (webObject t x₁) u₁) :
    (ResolutionCube.sideLeftUnitor u₁).val ⊚₀ (sideWebIso (zeroAddSymm _) (zeroAddSymm _)
        (unit (WebComplexes t 0 0) (unitComplex t 0)) f₁) =
      f₁ ⊚₀ (label t (WebSector.sideLeftUnitor x₁)).val := by
  have w := ExtensionSquare.lift_compare Source Target (sideLeftBasis) (x := x₁) f₁
  rw [ExtensionSquare.compare_then, ExtensionSquare.compare_insertL,
      ExtensionSquare.compare_identity] at w
  exact w

end

local notation "Routes" => ExtensionSquare (webWorlds t a b) (webWorlds t a b)
local notation "Source" => ((ExtensionSquare.comp (ExtensionSquare.insertR (webWorlds t a b) (webWorlds t 0 0) (through 0)) (sideOp (addZeroSymm _) (addZeroSymm _) t)) : Routes)
local notation "Target" => ((ExtensionSquare.identity (webWorlds t a b)) : Routes)

private def sideRightBasis : NatIso (Source).sourceFunctor (Target).sourceFunctor := by
  refine (matrixGenerators t a b).layoutOfGenerators (fun p => webLayout t
      (WebSector.sideRightUnitor p)) ?_
  intro p q f ok
  rw [webLayout_val, webLayout_val]
  rcases ok with ⟨_, _, h₁, rfl⟩
  rw [map_compFunctor, map_fixR (S := WebCategory t 0 0), map_ident]
  rw [e_matrixClass, sideBase_matrixClass, matrixClass_mul, matrixClass_mul]
  exact matrixClass_congr _ _ (by omega) (WebSector.sideRightUnitor_nat ..)

def sideRightUnitor (u₁ : WebComplexes t a b) :
    ChainIso (WebComplexes t a b) (juxtapose (addZeroSymm _) (addZeroSymm _) u₁ (unitComplex t 0))
      u₁ :=
  (ExtensionSquare.lift Source Target (sideRightBasis)).atObj u₁

variable {u₁ v₁ : WebComplexes t a b}
  {x₁ : Web a b}

lemma sideRightUnitor_nat (f₁ : (WebComplexes t a b).homComplex u₁ v₁) :
    (ResolutionCube.sideRightUnitor v₁).val ⊚₀ (map (sideFunctor (addZeroSymm _) (addZeroSymm _) t)
        (f₁ ⊗₀ (unit (WebComplexes t 0 0) (unitComplex t 0)))) =
      f₁ ⊚₀ (ResolutionCube.sideRightUnitor u₁).val := by
  have w := (ExtensionSquare.lift Source Target (sideRightBasis)).natural f₁
  rw [map_compFunctor, map_fixR, map_ident] at w
  exact w

lemma sideRightUnitor_foot (f₁ : (WebComplexes t a b).homComplex (webObject t x₁) u₁) :
    (ResolutionCube.sideRightUnitor u₁).val ⊚₀ (sideWebIso (addZeroSymm _) (addZeroSymm _) f₁
        (unit (WebComplexes t 0 0) (unitComplex t 0))) =
      f₁ ⊚₀ (label t (WebSector.sideRightUnitor x₁)).val := by
  have w := ExtensionSquare.lift_compare Source Target (sideRightBasis) (x := x₁) f₁
  rw [ExtensionSquare.compare_then, ExtensionSquare.compare_insertR,
      ExtensionSquare.compare_identity] at w
  exact w

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open _root_.OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open scoped WebSector.ColorSimp

variable {a b c d g h i j k : BoundaryDegree} {t : Base}

lemma RespectsFrame.stackLeftUnitor
    {u₁ : WebComplexes t a b}
    (A₁ : LabeledFrame u₁) :
    RespectsFrame (LabeledFrame.stack (LabeledFrame.through t a) A₁) A₁
      (ResolutionCube.stackLeftUnitor u₁) := by
  refine ⟨?_, fun _ => ⟨fun (_, k₁) => k₁, ?_, ?_⟩⟩
  · exact .refl _
  · rintro k₁; exact ⟨((), k₁), rfl⟩
  rintro ⟨_, k₁⟩
  refine ⟨(WebSector.stackLeftUnitor (A₁.base k₁)), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact .refl _
  · rw [phaseProfile_stack, phaseProfile_through, one_mul]
  · intro s
    dsimp only [LabeledFrame.through, LabeledFrame.stack]
    simp
  · have hg : (LabeledFrame.stack (LabeledFrame.through t a) A₁).stepLabel ((),k₁) = A₁.stepLabel k₁ := by rfl
    rw [hg, StepLabel.sign_self, one_smul]
    exact stackLeftUnitor_foot (A₁.decomposition.incl k₁)

lemma RespectsFrame.stackRightUnitor
    {u₁ : WebComplexes t a b}
    (A₁ : LabeledFrame u₁) :
    RespectsFrame (LabeledFrame.stack A₁ (LabeledFrame.through t b)) A₁
      (ResolutionCube.stackRightUnitor u₁) := by
  refine ⟨?_, fun _ => ⟨fun (k₁, _) => k₁, ?_, ?_⟩⟩
  · dsimp only [LabeledFrame.through, LabeledFrame.stack]; rw [List.append_nil]
  · rintro k₁; exact ⟨(k₁, ()), rfl⟩
  rintro ⟨k₁, _⟩
  refine ⟨(WebSector.stackRightUnitor (A₁.base k₁)), ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only [LabeledFrame.through, LabeledFrame.stack]; rw [List.append_nil]
  · rw [phaseProfile_stack, phaseProfile_through, mul_one]
  · intro s
    dsimp only [LabeledFrame.through, LabeledFrame.stack]
    simp
  · have hg : (LabeledFrame.stack A₁ (LabeledFrame.through t b)).stepLabel (k₁,()) = A₁.stepLabel k₁ := by dsimp only [LabeledFrame.through,LabeledFrame.stack]; rw
      [List.append_nil]
    rw [hg, StepLabel.sign_self, one_smul]
    exact stackRightUnitor_foot (A₁.decomposition.incl k₁)

lemma RespectsFrame.sideLeftUnitor
    {u₁ : WebComplexes t a b}
    (A₁ : LabeledFrame u₁) :
    RespectsFrame (LabeledFrame.side (LabeledFrame.through t 0) A₁ (zeroAddSymm _) (zeroAddSymm _))
      A₁ (ResolutionCube.sideLeftUnitor u₁) := by
  refine ⟨?_, fun _ => ⟨fun (_, k₁) => k₁, ?_, ?_⟩⟩
  · exact .refl _
  · rintro k₁; exact ⟨((), k₁), rfl⟩
  rintro ⟨_, k₁⟩
  refine ⟨(WebSector.sideLeftUnitor (A₁.base k₁)), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact .refl _
  · rw [phaseProfile_side, phaseProfile_through, one_mul, height_zero, PhaseProfile.lift_zero]
  · intro s
    dsimp only [LabeledFrame.through, LabeledFrame.side]
    simp
  · have hg : (LabeledFrame.side (LabeledFrame.through t 0) A₁ (zeroAddSymm _) (zeroAddSymm _)).stepLabel ((),k₁) = A₁.stepLabel k₁ := by rfl
    rw [hg, StepLabel.sign_self, one_smul]
    exact sideLeftUnitor_foot (A₁.decomposition.incl k₁)

lemma RespectsFrame.sideRightUnitor
    {u₁ : WebComplexes t a b}
    (A₁ : LabeledFrame u₁) :
    RespectsFrame (LabeledFrame.side A₁ (LabeledFrame.through t 0) (addZeroSymm _) (addZeroSymm _))
      A₁ (ResolutionCube.sideRightUnitor u₁) := by
  refine ⟨?_, fun _ => ⟨fun (k₁, _) => k₁, ?_, ?_⟩⟩
  · dsimp only [LabeledFrame.through, LabeledFrame.side]; rw [List.append_nil]
  · rintro k₁; exact ⟨(k₁, ()), rfl⟩
  rintro ⟨k₁, _⟩
  refine ⟨(WebSector.sideRightUnitor (A₁.base k₁)), ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only [LabeledFrame.through, LabeledFrame.side]; rw [List.append_nil]
  · rw [phaseProfile_side, phaseProfile_through, PhaseProfile.one_lift, mul_one]
  · intro s
    dsimp only [LabeledFrame.through, LabeledFrame.side]
    simp
  · have hg :
        (LabeledFrame.side A₁ (LabeledFrame.through t 0) (addZeroSymm _) (addZeroSymm _)).stepLabel
      (k₁,()) = A₁.stepLabel k₁ := by dsimp only [LabeledFrame.through,LabeledFrame.side]; rw [List.append_nil]
    rw [hg, StepLabel.sign_self, one_smul]
    exact sideRightUnitor_foot (A₁.decomposition.incl k₁)

lemma RespectsFrame.stackAssoc
    {u₁ : WebComplexes t a b} {u₂ : WebComplexes t b c} {u₃ : WebComplexes t c d}
    (A₁ : LabeledFrame u₁) (A₂ : LabeledFrame u₂) (A₃ : LabeledFrame u₃) :
    RespectsFrame (LabeledFrame.stack (LabeledFrame.stack A₁ A₂) A₃)
      (LabeledFrame.stack A₁ (LabeledFrame.stack A₂ A₃)) (ResolutionCube.stackAssoc u₁ u₂ u₃) := by
  refine ⟨?_, fun _ => ⟨fun ((k₁, k₂), k₃) => (k₁, (k₂, k₃)), ?_, ?_⟩⟩
  · dsimp only [LabeledFrame.stack]; rw [List.append_assoc]
  · rintro ⟨k₁, ⟨k₂, k₃⟩⟩; exact ⟨((k₁, k₂), k₃), rfl⟩
  rintro ⟨⟨k₁, k₂⟩, k₃⟩
  refine ⟨(WebSector.stackAssoc (A₁.base k₁) (A₂.base k₂) (A₃.base k₃)), ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only [LabeledFrame.stack]; rw [List.append_assoc]
  · rw [phaseProfile_stack, phaseProfile_stack, phaseProfile_stack, phaseProfile_stack, mul_assoc]
  · intro s
    dsimp only [LabeledFrame.stack]
    simp [List.append_assoc]
  · have hg :
        (LabeledFrame.stack (LabeledFrame.stack A₁ A₂) A₃).stepLabel ((k₁, k₂), k₃) =
          (LabeledFrame.stack A₁ (LabeledFrame.stack A₂ A₃)).stepLabel
      (k₁,(k₂,k₃)) := by dsimp only [LabeledFrame.stack]; rw [List.append_assoc]
    rw [hg, StepLabel.sign_self, one_smul]
    exact stackAssoc_foot (A₁.decomposition.incl k₁) (A₂.decomposition.incl k₂)
      (A₃.decomposition.incl k₃)

lemma RespectsFrame.sideAssoc (l : TripleSum a c g i) (r : TripleSum b d h j)
    {u₁ : WebComplexes t a b} {u₂ : WebComplexes t c d} {u₃ : WebComplexes t g h}
    (A₁ : LabeledFrame u₁) (A₂ : LabeledFrame u₂) (A₃ : LabeledFrame u₃) :
    RespectsFrame (LabeledFrame.side (LabeledFrame.side A₁ A₂ l.ab r.ab) A₃ l.left r.left)
      (LabeledFrame.side A₁
        (LabeledFrame.side A₂ A₃ l.bc r.bc) l.right r.right) (ResolutionCube.sideAssoc l r u₁ u₂ u₃) := by
  refine ⟨?_, fun _ => ⟨fun ((k₁, k₂), k₃) => (k₁, (k₂, k₃)), ?_, ?_⟩⟩
  · dsimp only [LabeledFrame.side]; rw [List.append_assoc]
  · rintro ⟨k₁, ⟨k₂, k₃⟩⟩; exact ⟨((k₁, k₂), k₃), rfl⟩
  rintro ⟨⟨k₁, k₂⟩, k₃⟩
  refine ⟨(WebSector.sideAssoc l r (A₁.base k₁) (A₂.base k₂) (A₃.base k₃)), ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only [LabeledFrame.side]; rw [List.append_assoc]
  · exact sideAssoc_phaseProfile ..
  · intro s
    dsimp only [LabeledFrame.side]
    simp [List.append_assoc]
  · have hg :
        (LabeledFrame.side (LabeledFrame.side A₁ A₂ l.ab r.ab) A₃ l.left r.left).stepLabel
          ((k₁, k₂), k₃) = (LabeledFrame.side A₁
      (LabeledFrame.side A₂ A₃ l.bc r.bc) l.right r.right).stepLabel (k₁,(k₂,k₃)) := by dsimp only [LabeledFrame.side]; rw
      [List.append_assoc]
    rw [hg, StepLabel.sign_self, one_smul]
    exact sideAssoc_foot l r (A₁.decomposition.incl k₁) (A₂.decomposition.incl k₂)
      (A₃.decomposition.incl k₃)

lemma RespectsFrame.interchange (l : i = a+d) (m : k = b+g) (r : j = c+h)
    {u₁ : WebComplexes t a b} {u₂ : WebComplexes t b c} {u₃ : WebComplexes t d g}
      {u₄ : WebComplexes t g h}
    (A₁ : LabeledFrame u₁) (A₂ : LabeledFrame u₂) (A₃ : LabeledFrame u₃) (A₄ : LabeledFrame u₄) :
    RespectsFrame (LabeledFrame.side (LabeledFrame.stack A₁ A₂) (LabeledFrame.stack A₃ A₄) l r)
      (LabeledFrame.stack (LabeledFrame.side A₁ A₃ l m) (LabeledFrame.side A₂ A₄ m r))
        (ResolutionCube.interchange l m r u₁ u₂ u₃ u₄) := by
  refine ⟨?_, fun nd => ⟨fun ((k₁, k₂), (k₃, k₄)) => ((k₁, k₃), (k₂, k₄)), ?_, ?_⟩⟩
  · exact StepLabel.perm_exchange ..
  · rintro ⟨⟨k₁, k₃⟩, ⟨k₂, k₄⟩⟩; exact ⟨((k₁, k₂), (k₃, k₄)), rfl⟩
  rintro ⟨⟨k₁, k₂⟩, ⟨k₃, k₄⟩⟩
  refine ⟨(WebSector.interchange l m r (A₁.base k₁) (A₂.base k₂) (A₃.base k₃) (A₄.base k₄)),
      ⟨?_, ?_, ?_⟩, ?_⟩
  · exact StepLabel.perm_exchange ..
  · exact interchange_phaseProfile ..
  · intro s
    dsimp only [LabeledFrame.stack, LabeledFrame.side]
    simp only [interchange_go, leftColors_glueColors, rightColors_glueColors, lo_pairColors, hi_pairColors]; exact StepLabel.perm_exchange ..
  · have dn :
        (((List.map StepLabel.name (A₁.stepLabel k₁)) ++ (A₂.stepLabel k₂).map StepLabel.name) ++
        ((A₃.stepLabel k₃).map StepLabel.name ++ (A₄.stepLabel k₄).map StepLabel.name)).Nodup := by
      simpa only [LabeledFrame.order] using nd
    rw [StepLabel.sign_exchange _ _ _ _ dn, LabeledFrame.weight_eq_shift,
        LabeledFrame.weight_eq_shift]
    exact interchange_foot l m r (A₁.decomposition.incl k₁) (A₂.decomposition.incl k₂)
      (A₃.decomposition.incl k₃) (A₄.decomposition.incl k₄) (A₂.decomposition.degree _)
        (A₃.decomposition.degree _)

lemma RespectsFrame.reduceStack
    {u₁ : WebComplexes .formal a b} {u₂ : WebComplexes .formal b c}
    (A₁ : LabeledFrame u₁) (A₂ : LabeledFrame u₂) :
    RespectsFrame (LabeledFrame.stack (LabeledFrame.specialize A₁) (LabeledFrame.specialize A₂))
      (LabeledFrame.specialize (LabeledFrame.stack A₁ A₂)) (reduceStack u₁ u₂) := by
  refine ⟨?_, fun _ => ⟨fun (k₁, k₂) => (k₁, k₂), ?_, ?_⟩⟩
  · exact .refl _
  · rintro ⟨k₁, k₂⟩; exact ⟨(k₁, k₂), rfl⟩
  rintro ⟨k₁, k₂⟩
  refine ⟨.refl _, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact .refl _
  · rfl
  · exact fun _ => .refl _
  · have hg :
        (LabeledFrame.stack (LabeledFrame.specialize A₁) (LabeledFrame.specialize A₂)).stepLabel
          (k₁, k₂) = (LabeledFrame.specialize (LabeledFrame.stack A₁ A₂)).stepLabel
      (k₁,k₂) := by rfl
    rw [hg, StepLabel.sign_self, one_smul, label_refl, right]
    exact reduceStack_foot (A₁.decomposition.incl k₁) (A₂.decomposition.incl k₂)

lemma RespectsFrame.reduceSide (l : i = a+c) (r : j = b+d)
    {u₁ : WebComplexes .formal a b} {u₂ : WebComplexes .formal c d}
    (A₁ : LabeledFrame u₁) (A₂ : LabeledFrame u₂) :
    RespectsFrame (LabeledFrame.side (LabeledFrame.specialize A₁) (LabeledFrame.specialize A₂) l r)
      (LabeledFrame.specialize (LabeledFrame.side A₁ A₂ l r)) (reduceSide l r u₁ u₂) := by
  refine ⟨?_, fun _ => ⟨fun (k₁, k₂) => (k₁, k₂), ?_, ?_⟩⟩
  · exact .refl _
  · rintro ⟨k₁, k₂⟩; exact ⟨(k₁, k₂), rfl⟩
  rintro ⟨k₁, k₂⟩
  refine ⟨.refl _, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact .refl _
  · rfl
  · exact fun _ => .refl _
  · have hg :
        (LabeledFrame.side (LabeledFrame.specialize A₁) (LabeledFrame.specialize A₂) l r).stepLabel
          (k₁, k₂) = (LabeledFrame.specialize (LabeledFrame.side A₁ A₂ l r)).stepLabel
      (k₁,k₂) := by rfl
    rw [hg, StepLabel.sign_self, one_smul, label_refl, right]
    exact reduceSide_foot l r (A₁.decomposition.incl k₁) (A₂.decomposition.incl k₂)

/-- The through-through comparison. -/
def sideThrough (l : c = a+b) (t : Base) :
    ChainIso (WebComplexes t c c) (juxtapose l l (unitComplex t a) (unitComplex t b))
      (unitComplex t c) :=
  (componentIso₂ (sideBase l l t) (through a) (through b)).symm.trans
    (label t (throughY l))

lemma RespectsFrame.sideThrough (l : c = a+b) (t : Base) :
    RespectsFrame ((LabeledFrame.through t a).side (LabeledFrame.through t b) l l)
      (LabeledFrame.through t c) (sideThrough l t) := by
  refine ⟨.refl _, fun _ => ⟨fun _ => (), fun _ => ⟨((), ()), rfl⟩, ?_⟩⟩
  rintro ⟨_, _⟩
  refine ⟨throughY l, ⟨.refl _, ?_, fun _ => .refl _⟩, ?_⟩
  · rw [phaseProfile_side, phaseProfile_through, phaseProfile_through, phaseProfile_through,
        PhaseProfile.one_lift, mul_one]
  · let r := componentIso₂ (sideBase l l t) (through a) (through b)
    change ((label t (throughY l)).val ⊚₀ r.inv) ⊚₀
      (map (sideFunctor l l t) (unit _ _ ⊗₀ unit _ _) ⊚₀ r.val) =
      StepLabel.sign [] [] • (unit _ _ ⊚₀ _)
    rw [tensor_unit, map_unit, left, assoc, r.inv_val, right, StepLabel.sign_self, left, one_smul]

def reduceUnit (a : BoundaryDegree) :
    ChainIso (WebComplexes .special a a) (unitComplex .special a) (ResolutionCube.reduce
        (unitComplex .formal a)) :=
  componentIso reduceBase (through a)

lemma RespectsFrame.reduceUnit (a : BoundaryDegree) :
    RespectsFrame (LabeledFrame.through .special a) (LabeledFrame.through .formal a).specialize
      (reduceUnit a) := by
  refine ⟨.refl _, fun _ => ⟨fun _ => (), fun _ => ⟨(), rfl⟩, fun _ => ?_⟩⟩
  refine ⟨.refl _, ⟨.refl _, rfl, fun _ => .refl _⟩, ?_⟩
  change (componentIso reduceBase (through a)).val ⊚₀ unit _ _ =
    StepLabel.sign [] [] • ((map reductionFunctor (unit _ _) ⊚₀ (componentIso reduceBase _).val) ⊚₀ _)
  rw [right, map_unit, left, label_refl, right, StepLabel.sign_self, one_smul]

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube
