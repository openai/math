module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.P3RangeShapiro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Principal


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Formal
open Common _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

lemma Sheet.richC {C : P4.Context} (D : Sheet C) (c : Child) (n : Node) :
    (D.venueC c n).Rich where
  subdivision X := (D.testsVC n X c).1
  shrink X := (D.testsVC n X c).2.1
  plump X := ⟨_, (D.testsVC n X c).2.2⟩

lemma Sheet.richYC {C : P4.Context} (D : Sheet C) (c : Child) (S) :
    (D.venueYC c S).Rich where
  subdivision X := (D.testsYC S X c).1
  shrink X := (D.testsYC S X c).2.1
  plump X := ⟨_, (D.testsYC S X c).2.2⟩

variable {C : P4.Context}

lemma Route.complexMap_eqC {n : Node} {X Y : Station n} (u : Route X Y)
    (c : Child) (D : Sheet C) (J : Finset ℝ) :
    u.complexMapC c D J =
      (faceCochain (-1) J).map ((X.foldC c D).go (Y.foldC c D) (u.transport.send (D.venueC c n))) := by
  have : u.systemMapC c D = u.transport.send (D.venueC c n) :=
    by unfold Route.systemMapC; rw [D.flow_reflC]
  rw [← this]

namespace geographic

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) (M : FRep (GalS K S))
    (c : Child) (D : Sheet C) (J : Finset ℝ)

variable {T : Finset Nat.Primes}

local notation "B" => FRep.coindRam i h M
local notation "R" => rational S
local notation "A" => geographic i h r
local notation "rP" => rational_partitions S
local notation "aP" => geographic_partitions i h r
local notation "k" => SPlace.below (K := K) ℚ

abbrev meroMapC : (R).meroC c D J B ⟶ (A).meroC c D J M :=
  (globRoute i h r M).complexMapC c D J

abbrev laurentMapC (w : SPlace K T) :
    (R).laurentC c D J B (k w).val ⟶ (A).laurentC c D J M w.val :=
  (locRoute i h r M rfl).complexMapC c D J

lemma meroSquareC :
    (R).meroEvalC c D J B ≫ meroMapC i h r M c D J =
      (D.CWC c).map (meroAmbient i h M) ≫ (A).meroEvalC c D J M :=
  (globRoute i h r M).eval_naturalC c D J

lemma laurentSquareC (w : SPlace K T) :
    (R).laurentEvalC c D J B (k w).val ≫ laurentMapC i h r M c D J w =
      (D.CWC c).map (laurentAmbient i h r M w) ≫
        (A).laurentEvalC c D J M w.val :=
  (locRoute i h r M (w := w.val) rfl).eval_naturalC c D J

lemma meroMap_locAtC (w : SPlace K T) :
    meroMapC i h r M c D J ≫ (A).locAtC c D J M w.val =
      (R).locAtC c D J B (k w).val ≫ laurentMapC i h r M c D J w := by
  unfold meroMapC Atlas.locAtC laurentMapC
  rw [← Route.trans_complexMapC, ← Route.trans_complexMapC]
  exact Route.complexMap_congrC _ _ (Route.faceMap_congrC _ _
    (Transport.Hom.systemMap_ext _ _ _ (fun _ _ => turn_square i h r M rfl))) J

abbrev placesMapC : (R).placesC c D J B ⟶ (A).placesC c D J M :=
  ((A).placesPartsC c D J M).lift fun w =>
    ((R).placesPartsC c D J B).π (k w) ≫ laurentMapC i h r M c D J w

lemma placesMap_πC (w) :
    placesMapC i h r M c D J ≫ ((A).placesPartsC c D J M).π w =
      ((R).placesPartsC c D J B).π (k w) ≫ laurentMapC i h r M c D J w :=
  Parts.lift_π ..

lemma meroMap_locC :
    meroMapC i h r M c D J ≫ (A).locC c D J M =
      (R).locC c D J B ≫ placesMapC i h r M c D J := by
  refine Parts.π_ext ((A).placesPartsC c D J M) fun w => ?_
  rw [Category.assoc, Atlas.loc_πC, meroMap_locAtC, Category.assoc,
    placesMap_πC, ← Category.assoc, Atlas.loc_πC]

lemma placesSquareC :
    (R).placesEvalC c D J B ≫ placesMapC i h r M c D J =
      (D.CWC c).map (placesAmbient i h r M) ≫
        (A).placesEvalC c D J M := by
  refine Parts.π_ext ((A).placesPartsC c D J M) fun w => ?_
  rw [Category.assoc, placesMap_πC, ← Category.assoc, Atlas.placesEval_πC,
    Category.assoc, laurentSquareC, Category.assoc, Atlas.placesEval_πC,
    ← (D.CWC c).map_comp_assoc, ← (D.CWC c).map_comp_assoc, placesAmbient_π]

abbrev compactMapC : (R).compactC c D J B ⟶ (A).compactC c D J M :=
  mappingFiber.map _ _ _ _ (meroMap_locC i h r M c D J)

lemma compactSquareC :
    (R).evalC c D J B ≫ compactMapC i h r M c D J =
      (D.CWC c).map (compactAmbient i h r M) ≫
        (A).evalC c D J M := by
  unfold Atlas.evalC compactMapC compactAmbient
  rw [mappingFiber.mapOver_map, mappingFiber.map_mapOver]
  exact agreeOver (D.PWC c) (meroSquareC ..) (placesSquareC ..)

local notation "Q" => fun v => Sheet.venueC D c (Node.laur v)

abbrev leftFoldC (v : SPlace ℚ T) : Fold Pro.const (leftSystem i h M Q v) :=
  ((R).L B v.val).foldC c D

abbrev rightFoldC (w : SPlace K T) : Fold Pro.const (rightSystem i h r M Q w) :=
  ((A).L M w.val).foldC c D

lemma laurentMap_eqC (w : SPlace K T) :
    laurentMapC i h r M c D J w = (faceCochain (-1) J).map
      ((leftFoldC i h M c D (k w)).go (rightFoldC i h r M c D w) (locArrow i h r M Q w)) :=
  (locRoute i h r M (w := w.val) rfl).complexMap_eqC c D J

abbrev principalMapC : (R).principalC c D J B ⟶ (A).principalC c D J M :=
  (faceCochain (-1) J).map ((((R).M B).foldYC c D).go (((A).M M).foldYC c D)
    ((globRoute i h r M).transport.send (D.venueYC c S)))

lemma quotSquareC :
    placesMapC i h r M c D J ≫ (aP).quotC c D J M =
      (rP).quotC c D J B ≫ principalMapC i h r M c D J := by
  have s : FiberSquare k ((rP).quotAtC c D J B) ((aP).quotAtC c D J M)
      (laurentMapC i h r M c D J) (principalMapC i h r M c D J) := by
    rw [funext (laurentMap_eqC i h r M c D J)]
    exact (faceSquare i h r M Q (D.quotFlowC c)
      (leftFoldC i h M c D) (rightFoldC i h r M c D)
      (((R).M B).foldYC c D) (((A).M M).foldYC c D)).map _
  exact s.comm _ _ _ (placesMap_πC i h r M c D J)

lemma compact_toPrincipalC (x y : ℤ) (e : x+1=y) :
    homologyMap (compactMapC i h r M c D J) y ≫ (aP).toPrincipalC c D J M x y e =
      (rP).toPrincipalC c D J B x y e ≫ homologyMap (principalMapC i h r M c D J) x :=
  principalArrow_natural _ _ _ _ _ (meroMap_locC ..) (quotSquareC ..) _ _ _

private lemma wire_isoC {X Y : CochainComplex (ModuleCat ℤ) ℤ} {f : X ⟶ Y}
    (z : ℤ) (_ : QuasiIso f) : IsIso (homologyMap ((D.CWC c).map f) z) :=
  inferInstance

variable (live : (J : Set ℝ) ⊆ C.model.axes) (z : ℤ)
include live

theorem meroProjectionC :
    Epi (homologyMap (meroMapC i h r M c D J) z) ∧
      (z < J.card - 1 → IsIso (homologyMap (meroMapC i h r M c D J) z)) := by
  rw [meroMapC, Route.complexMap_eqC]
  exact projection i h r M J live C.model.infinite_axes (D.richC c _) _ _ z

theorem principalProjectionC :
    Epi (homologyMap (principalMapC i h r M c D J) z) ∧
      (z < J.card - 1 → IsIso (homologyMap (principalMapC i h r M c D J) z)) :=
  projection i h r M J live C.model.infinite_axes (D.richYC c _) _ _ z

theorem laurentProjectionC :
    ProjectsOver (z < J.card - 1)
      (fun v : SPlace ℚ T => ((R).laurentC c D J B v.val).homology z) k
      (fun w => homologyMap (laurentMapC i h r M c D J w) z) := by
  simp_rw [laurentMap_eqC]
  exact projection_local i h r M Q (leftFoldC i h M c D) (rightFoldC i h r M c D) J
    (fun _ => D.richC c _) live C.model.infinite_axes z

theorem compactProjectionC :
    Epi (homologyMap (compactMapC i h r M c D J) z) ∧
      (z < J.card → IsIso (homologyMap (compactMapC i h r M c D J) z)) := by
  have p := principalProjectionC i h r M c D J live (z-1)
  constructor
  · rw [← epi_comp_iff_of_isIso _ ((aP).toPrincipalC c D J M _ _ (sub_add_cancel z 1)),
      compact_toPrincipalC, epi_comp_iff_of_epi]
    exact p.1
  · intro hz
    rw [← isIso_comp_right_iff _ ((aP).toPrincipalC c D J M _ _ (sub_add_cancel z 1)),
      compact_toPrincipalC, isIso_comp_left_iff]
    exact p.2 (by omega)

theorem transfer_compactC (hz : z < J.card) (e : IsIso ((R).alphaC c D J B z)) :
    IsIso ((A).alphaC c D J M z) := by
  rw [Atlas.isIso_alpha_iffC] at e ⊢
  exact turn_iso (homologyMap_square (compactSquareC i h r M c D J) z)
    ((compactProjectionC i h r M c D J live z).2 hz)
    (wire_isoC c D z (quasiCompactAmbient ..)) e

theorem transfer_laurentC (hz : z < J.card - 1) (w : SPlace K T) :
    (Mono ((R).laurentAlphaC c D J B (k w).val z) → Mono ((A).laurentAlphaC c D J M w.val z)) ∧
    (IsIso ((R).laurentAlphaC c D J B (k w).val z) → IsIso ((A).laurentAlphaC c D J M w.val z)) := by
  simp only [Atlas.mono_laurentAlpha_iffC, Atlas.isIso_laurentAlpha_iffC]
  exact down_split (splitAmbient i h r M
      ((D.CWC c) ⋙ homologyFunctor (PIP C) _ z) (fun hf => wire_isoC c D z hf))
    ((laurentProjectionC i h r M c D J live z).splits hz)
    (fun v => homologyMap ((R).laurentEvalC c D J B v.val) z)
    (fun u => homologyMap ((A).laurentEvalC c D J M u.val) z)
    (fun u => homologyMap_square (laurentSquareC i h r M c D J u) z) w

end geographic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
