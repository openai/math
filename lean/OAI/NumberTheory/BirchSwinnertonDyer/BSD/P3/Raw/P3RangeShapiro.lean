module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.CompactPrincipal


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

variable {C : P4.Context}

namespace geographic

/-! ### Shared with formal mode -/

section

variable {I J : Type} {C : Type*} [Category* C] [Abelian C] {k : J → I}

lemma down_split {X X' : I → C} {Y Y' : J → C}
    {f : ∀ j, X (k j) ⟶ Y j} {g : ∀ j, X' (k j) ⟶ Y' j}
    (hf : SplitsOver X k f) (hg : SplitsOver X' k g)
    (u : ∀ i, X i ⟶ X' i) (v : ∀ j, Y j ⟶ Y' j)
    (e : ∀ j, u (k j) ≫ g j = f j ≫ v j) (j) :
    (Mono (u (k j)) → Mono (v j)) ∧ (IsIso (u (k j)) → IsIso (v j)) := by
  have fm : Mono (hf.incl j) := mono_of_mono_fac (hf.incl_proj j)
  have ge : Epi (g j) := epi_of_epi_fac (hg.incl_proj j)
  have m (_ : Mono (u (k j))) : Mono (v j) :=
    mono_of_mono_fac (hf.incl_natural hg u v e j).symm
  refine ⟨m, fun h => ?_⟩
  have := m inferInstance
  have : Epi (v j) := epi_of_epi_fac (e j).symm
  exact isIso_of_mono_of_epi _

private lemma presents_iso {Y : J → C} {W V : C} (p : Parts Y V) (u : W ⟶ V) (h : IsIso u)
    {f : ∀ j, W ⟶ Y j} (e : ∀ j, u ≫ p.π j = f j) :
    Presents f := by
  refine ⟨⟨fun j => p.ι j ≫ inv u, fun j => u ≫ p.π j,
    fun j => by simp, fun n => by simp [p.ι_π_ne n], ?_⟩, funext e⟩
  refine ⟨p.support, ?_⟩
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc _ _ (inv u), ← Preadditive.sum_comp, p.total_support]
  simp

private lemma split_per_fiber [Finite J]
    {X : I → CochainComplex (ModuleCat ℤ) ℤ} {Y : J → CochainComplex (ModuleCat ℤ) ℤ}
    (F : CochainComplex (ModuleCat ℤ) ℤ ⥤ C) [F.Additive]
    (f : ∀ i j, k j = i → (X i ⟶ Y j))
    (h : ∀ i, IsIso (F.map (piComplex.lift fun j : {j // k j = i} => f i j.val j.prop))) :
    SplitsOver (fun i => F.obj (X i)) k (fun j => F.map (f _ j rfl)) := by
  intro i
  refine presents_iso ((piComplex.parts _).map F) _ (h i) ?_
  rintro ⟨j, rfl⟩
  change _ ≫ F.map _ = 𝟙 _ ≫ _
  rw [← F.map_comp, Category.id_comp]; rfl

omit [Abelian C] in
lemma turn_iso {U V W T : C} {a : U ⟶ V} {b : V ⟶ T} {c : U ⟶ W} {d : W ⟶ T}
    (e : a ≫ b = c ≫ d) (_ : IsIso b) (_ : IsIso c) (_ : IsIso a) : IsIso d := by
  rw [← isIso_comp_left_iff c, ← e]
  infer_instance

end

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) (M : FRep (GalS K S))
    (D : Sheet C) (J : Finset ℝ)

variable {T : Finset Nat.Primes}

local notation "B" => FRep.coindRam i h M
local notation "R" => rational S
local notation "A" => geographic i h r
local notation "rP" => rational_partitions S
local notation "aP" => geographic_partitions i h r
local notation "k" => SPlace.below (K := K) ℚ

abbrev meroAmbient :
    (B).obj.homogeneous ⟶ M.obj.homogeneous :=
  M.obj.ambientGlobalShapiro i h

abbrev laurentAmbient (w : SPlace K T) :
    ((B).obj.loc (R).ref (k w).val).ambient ((R).ref.loc (k w).val) ⟶
      (M.obj.loc (A).ref w.val).ambient ((A).ref.loc w.val) :=
  M.obj.ambientPlaceShapiro i h _ _ rfl

abbrev placesAmbient :
    (B).obj.ambientLocal (R).ref ⟶ M.obj.ambientLocal (A).ref :=
  M.obj.ambientLocalShapiro i h _ _

lemma placesAmbient_π (w) :
    placesAmbient i h r M ≫ ((A).ambientParts M).π w =
      ((R).ambientParts B).π (k w) ≫ laurentAmbient i h r M w := rfl

lemma meroAmbient_loc :
    meroAmbient i h M ≫ M.obj.ambientLocMap (A).ref =
      (B).obj.ambientLocMap (R).ref ≫ placesAmbient i h r M :=
  M.obj.ambientGlobalShapiro_square i h _ _

abbrev compactAmbient :
    (B).obj.ambientCompact (R).ref ⟶ M.obj.ambientCompact (A).ref :=
  mappingFiber.map _ _ _ _ (meroAmbient_loc i h r M)

lemma quasiCompactAmbient : QuasiIso (compactAmbient i h r M) :=
  M.obj.ambientCompactShapiro_quasiIso i h _ _


lemma quasiMeroAmbient : QuasiIso (meroAmbient i h M) :=
  M.obj.ambientGlobalShapiro_quasiIso i h

lemma splitAmbient
    {D : Type*} [Category* D] [Abelian D]
    (F : CochainComplex (ModuleCat ℤ) ℤ ⥤ D) [F.Additive]
    (q : ∀ {X Y} {f : X ⟶ Y}, QuasiIso f → IsIso (F.map f)) :
    SplitsOver (fun v : SPlace ℚ T =>
      F.obj (((B).obj.loc (R).ref v.val).ambient ((R).ref.loc v.val))) k
      (fun w => F.map (laurentAmbient i h r M w)) := by
  let X (v : SPlace ℚ T) :=
    ((B).obj.loc (R).ref v.val).ambient ((R).ref.loc v.val)
  let Y (u : SPlace K T) :=
    (M.obj.loc (A).ref u.val).ambient ((A).ref.loc u.val)
  let f v u (e : k u = v) : X v ⟶ Y u :=
    M.obj.ambientPlaceShapiro i h _ _ (congrArg Subtype.val e)
  exact split_per_fiber F f (fun v => q
    (M.obj.ambientPlaceShapiro_quasiIso i h _ _ (Above.fiberS K v)))

end geographic

/-! ### Actual complexes -/

lemma Sheet.rich (D : Sheet C) (n : Node) : (D.venue n).Rich where
  subdivision := D.subdivisionV n
  shrink X := (D.testsV n X 1).shrink
  plump X := ⟨_, (Paths.node D n).plump X⟩

lemma Sheet.richY (D : Sheet C) (S) : (D.venueY S).Rich where
  subdivision := D.subdivisionY S
  shrink X := (D.testsY S X 1).shrink
  plump X := ⟨_, (Paths.principal D S).plump X⟩

lemma Route.complexMap_eq {n : Node} {X Y : Station n} (u : Route X Y)
    (D : Sheet C) (J : Finset ℝ) :
    u.complexMap D J =
      (faceCochain (-1) J).map ((X.fold D).go (Y.fold D) (u.transport.send (D.venue n))) := by
  have : u.systemMap D = u.transport.send (D.venue n) :=
    by unfold Route.systemMap; rw [D.flow_refl]
  rw [← this]

namespace geographic

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) (M : FRep (GalS K S))
    (D : Sheet C) (J : Finset ℝ)

variable {T : Finset Nat.Primes}

local notation "B" => FRep.coindRam i h M
local notation "R" => rational S
local notation "A" => geographic i h r
local notation "rP" => rational_partitions S
local notation "aP" => geographic_partitions i h r
local notation "k" => SPlace.below (K := K) ℚ

abbrev meroMap : (R).mero D J B ⟶ (A).mero D J M :=
  (globRoute i h r M).complexMap D J

abbrev laurentMap (w : SPlace K T) :
    (R).laurent D J B (k w).val ⟶ (A).laurent D J M w.val :=
  (locRoute i h r M rfl).complexMap D J

lemma meroSquare :
    (R).meroEval D J B ≫ meroMap i h r M D J =
      D.CW.map (meroAmbient i h M) ≫ (A).meroEval D J M :=
  (globRoute i h r M).eval_natural D J

lemma laurentSquare (w : SPlace K T) :
    (R).laurentEval D J B (k w).val ≫ laurentMap i h r M D J w =
      D.CW.map (laurentAmbient i h r M w) ≫
        (A).laurentEval D J M w.val :=
  (locRoute i h r M (w := w.val) rfl).eval_natural D J

lemma meroMap_locAt (w : SPlace K T) :
    meroMap i h r M D J ≫ (A).locAt D J M w.val =
      (R).locAt D J B (k w).val ≫ laurentMap i h r M D J w := by
  unfold meroMap Atlas.locAt laurentMap
  rw [← Route.trans_complexMap, ← Route.trans_complexMap]
  exact Route.complexMap_congr _ _ (Route.faceMap_congr _ _
    (Route.systemMap_ext _ _ (fun _ _ => turn_square i h r M rfl) D)) J

abbrev placesMap : (R).places D J B ⟶ (A).places D J M :=
  ((A).placesParts D J M).lift fun w =>
    ((R).placesParts D J B).π (k w) ≫ laurentMap i h r M D J w

lemma placesMap_π (w) :
    placesMap i h r M D J ≫ ((A).placesParts D J M).π w =
      ((R).placesParts D J B).π (k w) ≫ laurentMap i h r M D J w :=
  Parts.lift_π ..

lemma meroMap_loc :
    meroMap i h r M D J ≫ (A).loc D J M =
      (R).loc D J B ≫ placesMap i h r M D J := by
  refine Parts.π_ext ((A).placesParts D J M) fun w => ?_
  rw [Category.assoc, Atlas.loc_π, meroMap_locAt, Category.assoc,
    placesMap_π, ← Category.assoc, Atlas.loc_π]

lemma placesSquare :
    (R).placesEval D J B ≫ placesMap i h r M D J =
      D.CW.map (placesAmbient i h r M) ≫
        (A).placesEval D J M := by
  refine Parts.π_ext ((A).placesParts D J M) fun w => ?_
  rw [Category.assoc, placesMap_π, ← Category.assoc, Atlas.placesEval_π,
    Category.assoc, laurentSquare, Category.assoc, Atlas.placesEval_π,
    ← D.CW.map_comp_assoc, ← D.CW.map_comp_assoc, placesAmbient_π]

abbrev compactMap : (R).compact D J B ⟶ (A).compact D J M :=
  mappingFiber.map _ _ _ _ (meroMap_loc i h r M D J)

lemma compactSquare :
    (R).eval D J B ≫ compactMap i h r M D J =
      D.CW.map (compactAmbient i h r M) ≫
        (A).eval D J M := by
  unfold Atlas.eval compactMap compactAmbient
  rw [mappingFiber.mapOver_map, mappingFiber.map_mapOver]
  exact agreeOver D.PW (meroSquare ..) (placesSquare ..)

local notation "Q" => fun v => Sheet.venue D (Node.laur v)

abbrev leftFold (v : SPlace ℚ T) : Fold Pro.const (leftSystem i h M Q v) :=
  ((R).L B v.val).fold D

abbrev rightFold (w : SPlace K T) : Fold Pro.const (rightSystem i h r M Q w) :=
  ((A).L M w.val).fold D

lemma laurentMap_eq (w : SPlace K T) :
    laurentMap i h r M D J w = (faceCochain (-1) J).map
      ((leftFold i h M D (k w)).go (rightFold i h r M D w) (locArrow i h r M Q w)) :=
  (locRoute i h r M (w := w.val) rfl).complexMap_eq D J

abbrev principalMap : (R).principal D J B ⟶ (A).principal D J M :=
  (faceCochain (-1) J).map ((((R).M B).foldY D).go (((A).M M).foldY D)
    ((globRoute i h r M).transport.send (D.venueY S)))

lemma quotSquare :
    placesMap i h r M D J ≫ (aP).quot D J M =
      (rP).quot D J B ≫ principalMap i h r M D J := by
  have s : FiberSquare k ((rP).quotAt D J B) ((aP).quotAt D J M)
      (laurentMap i h r M D J) (principalMap i h r M D J) := by
    rw [funext (laurentMap_eq i h r M D J)]
    exact (faceSquare i h r M Q D.quotFlow
      (leftFold i h M D) (rightFold i h r M D)
      (((R).M B).foldY D) (((A).M M).foldY D)).map _
  exact s.comm _ _ _ (placesMap_π i h r M D J)

lemma compact_toPrincipal (x y : ℤ) (e : x+1=y) :
    homologyMap (compactMap i h r M D J) y ≫ (aP).toPrincipal D J M x y e =
      (rP).toPrincipal D J B x y e ≫ homologyMap (principalMap i h r M D J) x :=
  principalArrow_natural _ _ _ _ _ (meroMap_loc ..) (quotSquare ..) _ _ _

private lemma wire_iso {X Y : CochainComplex (ModuleCat ℤ) ℤ} {f : X ⟶ Y}
    (z : ℤ) (_ : QuasiIso f) : IsIso (homologyMap (D.CW.map f) z) :=
  inferInstance

variable (live : (J : Set ℝ) ⊆ C.model.axes) (z : ℤ)
include live

theorem meroProjection :
    Epi (homologyMap (meroMap i h r M D J) z) ∧
      (z < J.card - 1 → IsIso (homologyMap (meroMap i h r M D J) z)) := by
  rw [meroMap, Route.complexMap_eq]
  exact projection i h r M J live C.model.infinite_axes (D.rich _) _ _ z

theorem principalProjection :
    Epi (homologyMap (principalMap i h r M D J) z) ∧
      (z < J.card - 1 → IsIso (homologyMap (principalMap i h r M D J) z)) :=
  projection i h r M J live C.model.infinite_axes (D.richY _) _ _ z

theorem laurentProjection :
    ProjectsOver (z < J.card - 1)
      (fun v : SPlace ℚ T => ((R).laurent D J B v.val).homology z) k
      (fun w => homologyMap (laurentMap i h r M D J w) z) := by
  simp_rw [laurentMap_eq]
  exact projection_local i h r M Q (leftFold i h M D) (rightFold i h r M D) J
    (fun _ => D.rich _) live C.model.infinite_axes z

theorem compactProjection :
    Epi (homologyMap (compactMap i h r M D J) z) ∧
      (z < J.card → IsIso (homologyMap (compactMap i h r M D J) z)) := by
  have p := principalProjection i h r M D J live (z-1)
  constructor
  · rw [← epi_comp_iff_of_isIso _ ((aP).toPrincipal D J M _ _ (sub_add_cancel z 1)),
      compact_toPrincipal, epi_comp_iff_of_epi]
    exact p.1
  · intro hz
    rw [← isIso_comp_right_iff _ ((aP).toPrincipal D J M _ _ (sub_add_cancel z 1)),
      compact_toPrincipal, isIso_comp_left_iff]
    exact p.2 (by omega)

theorem transfer_compact (hz : z < J.card) (e : IsIso ((R).alpha D J B z)) :
    IsIso ((A).alpha D J M z) := by
  rw [Atlas.isIso_alpha_iff] at e ⊢
  exact turn_iso (homologyMap_square (compactSquare i h r M D J) z)
    ((compactProjection i h r M D J live z).2 hz)
    (wire_iso D z (quasiCompactAmbient ..)) e

theorem transfer_laurent (hz : z < J.card - 1) (w : SPlace K T) :
    (Mono ((R).laurentAlpha D J B (k w).val z) → Mono ((A).laurentAlpha D J M w.val z)) ∧
    (IsIso ((R).laurentAlpha D J B (k w).val z) → IsIso ((A).laurentAlpha D J M w.val z)) := by
  simp only [Atlas.mono_laurentAlpha_iff, Atlas.isIso_laurentAlpha_iff]
  exact down_split (splitAmbient i h r M
      (D.CW ⋙ homologyFunctor (Book C) _ z) (fun hf => wire_iso D z hf))
    ((laurentProjection i h r M D J live z).splits hz)
    (fun v => homologyMap ((R).laurentEval D J B v.val) z)
    (fun u => homologyMap ((A).laurentEval D J M u.val) z)
    (fun u => homologyMap_square (laurentSquare i h r M D J u) z) w

end geographic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
