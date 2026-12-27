module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Partition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.ComplexY
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold.FoldRows

/-!
# Principal sequence

On global stars, the global station and all local stations fit into a
short exact row ending at the principal system (station Y). Indeed
the scalar principal sequence persists under the global label twist
(the row of label sectors is a summand). Its middle, indexed by rational
S-places, splits further by `Partitions` into the local systems.
This row folds to a short exact row on faces, hence on complexes.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits SharedCat Common

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (A : Atlas K S)
    {p : A.Partitions}
    {C : P4.Context} (D : Sheet C) {E F : Sheet C}
    (J : Finset ℝ)
    {N N' N'' : FRep (GalS K S)}


abbrev principal (N : FRep (GalS K S)) : CochainComplex (Book C) ℤ :=
  (A.M N).complexY D J

abbrev principalFunctor :
    FRep (GalS K S) ⥤ CochainComplex (Book C) ℤ where
  obj N := A.principal D J N
  map f := (A.coeffM f).complexMapY D J
  map_id := (A.glob.complexY D (globDial K S) J).map_id
  map_comp := (A.glob.complexY D (globDial K S) J).map_comp

instance : (A.principalFunctor D J).Additive :=
  inferInstanceAs (A.glob.complexY D (globDial K S) J).Additive

lemma principalFunctor_obj (N : FRep (GalS K S)) :
    (A.principalFunctor D J).obj N = A.principal D J N := rfl

lemma principalFunctor_map (f : N ⟶ N') :
    (A.principalFunctor D J).map f = (A.coeffM f).complexMapY D J := rfl

lemma principal_isSES {f : N ⟶ N'} {g : N' ⟶ N''} (h : FRep.SES f g) :
    IsSES ((A.principalFunctor D J).map f) ((A.principalFunctor D J).map g) :=
  A.glob.complexY_isSES D (globDial K S) J h

variable (N)

abbrev localNarrow (w : Place K) :=
  narrow (live := C.model.axes) (C := Curr C) (Node.toLaur S (A.down w))

abbrev localSystem (w : Place K) :=
  (A.localNarrow w).obj ((A.L N w).system D)

abbrev sheetDock (v : SPlace ℚ S) :=
  A.dock (fun v => D.venue (.laur v)) N v.val

abbrev toDock (v : SPlace ℚ S) : (A.M N).system D ⟶ A.sheetDock D N v :=
  (A.M N).transport.flow (D.localFlow v)

abbrev ofDock (v : SPlace ℚ S) : A.sheetDock D N v ⟶ (A.M N).systemY D :=
  (A.M N).transport.flow (D.quotFlow v)

lemma dockSES : RowSES (A.toDock D N) (A.ofDock D N) :=
  (A.M N).transport.flow_ses _ _ fun a => D.principalSES a N.ab

namespace Partitions

variable {A} (p)

abbrev sheetPick (w) : A.sheetDock D N (p.dest w) ⟶ A.localSystem D N w.val :=
  A.pick (fun v => D.venue (.laur v)) N w.val

lemma sheetSplit : SplitsOver (A.sheetDock D N) p.dest (p.sheetPick D N) :=
  p.pick_split (fun v => D.venue (.laur v)) N

@[reassoc] lemma toDock_pick (w) :
    A.toDock D N (p.dest w) ≫ p.sheetPick D N w =
      (A.locRoute N w.val).systemMap D := by
  unfold toDock sheetPick pick Route.systemMap
  rw [Transport.Hom.flow_systemMap]
  exact congrArg _ (Venue.Flow.ext fun _ _ => Category.comp_id _)

/-- Laurent to principal, on short global stars. -/
abbrev systemQuot (w : SPlace K S) :
    A.localSystem D N w.val ⟶ (A.M N).systemY D :=
  (p.sheetSplit D N).incl w ≫ A.ofDock D N (p.dest w)

lemma principalSystemSES :
    RowSES (W := fun w : SPlace K S => A.localSystem D N w.val)
      (fun w => (A.locRoute N w.val).systemMap D) (p.systemQuot D N) := by
  have e := (A.dockSES D N).split (p.sheetSplit D N)
  simp_rw [p.toDock_pick] at e
  exact e


section Square

variable {D N}

lemma systemQuot_square (d : D ≤ E)
    (r : Route (A.M N) (A.M N'))
    (s : ∀ w, Route (A.L N w) (A.L N' w))
    (h : ∀ w, r.trans (A.locRoute N' w) = (A.locRoute N w).trans (s w)) (w : SPlace K S) :
    p.systemQuot D N w ≫ r.transport.systemMap (Sheet.flowY d S) =
      (A.localNarrow w.val).map
        ((s w.val).transport.systemMap (Sheet.flow d le_rfl)) ≫ p.systemQuot E N' w := by
  let u (v) : A.sheetDock D N v ⟶ A.sheetDock E N' v :=
    r.transport.systemMap (Sheet.localInc d v)
  let t (w : SPlace K S) : A.localSystem D N w.val ⟶ A.localSystem E N' w.val :=
    (A.localNarrow w.val).map ((s w.val).transport.systemMap (Sheet.flow d le_rfl))
  have pick_eq (w) :
      u (p.dest w) ≫ p.sheetPick E N' w = p.sheetPick D N w ≫ t w := by
    unfold u t sheetPick pick
    rw [← Route.systemMap_trans, ← Route.systemMap_trans, h]
    exact congrArg _ (Venue.Flow.ext fun _ _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)
  have inc_eq := (p.sheetSplit D N).incl_natural (p.sheetSplit E N') u t pick_eq w
  have q_eq (v) :
      A.ofDock D N v ≫ r.transport.systemMap (Sheet.flowY d S) =
        u v ≫ A.ofDock E N' v := by
    unfold ofDock u
    rw [Transport.Hom.flow_systemMap, Transport.Hom.systemMap_flow, Sheet.quotFlow_inc]
  unfold systemQuot
  rw [Category.assoc, q_eq, ← Category.assoc, inc_eq, Category.assoc]

@[reassoc] lemma systemQuot_naturality (D : Sheet C) (f : N ⟶ N') (w : SPlace K S) :
    p.systemQuot D N w ≫ (A.coeffM f).systemMapY D =
      (A.localNarrow w.val).map ((A.coeffL w.val f).systemMap D) ≫ p.systemQuot D N' w :=
  p.systemQuot_square le_rfl _ (fun w => A.coeffL w f) (A.coeff_loc f) w

@[reassoc] lemma systemQuot_inc (d : D ≤ E) (N) (w : SPlace K S) :
    p.systemQuot D N w ≫ (A.M N).systemIncY d =
      (A.localNarrow w.val).map ((A.L N w.val).systemInc d) ≫ p.systemQuot E N w :=
  p.systemQuot_square (N := N) (N' := N) d (.refl _) (fun _ => .refl _)
    (fun _ => (Route.refl_trans _).trans (Route.trans_refl _).symm) w

end Square

/-- Laurent to principal on faces. -/
abbrev faceQuot (w : SPlace K S) : (A.L N w.val).faces D ⟶ (A.M N).facesY D :=
  (((A.L N w.val).fold D).narrowTo (Node.toLaur S _)).map
    ((A.M N).foldY D) le_rfl (p.systemQuot D N w)

@[reassoc] lemma faceQuot_proj (w) (s a) (ha : s ⊆ a.val.face) :
    (p.faceQuot D N w).app s ≫ (A.M N).projY D a ha =
      (A.L N w.val).proj D (a.up (Node.toLaur S _)) ha ≫
        Pro.const.map ((p.systemQuot D N w).app a) :=
  (((A.L N w.val).fold D).narrowTo (Node.toLaur S _)).map_proj _ _ _ _ _ _

lemma principalFaceSES :
    RowSES (W := fun w : SPlace K S => (A.L N w.val).faces D)
      (fun w => (A.locRoute N w.val).faceMap D) (p.faceQuot D N) :=
  ((A.M N).fold D).rowSES ((A.M N).foldY D)
    (W := fun w : SPlace K S => A.localSystem D N w.val)
    (fun w => ((A.L N w.val).fold D).narrowTo (Node.toLaur S _))
    ((A.M N).regular D)
    (fun w => ((A.L N w.val).subdivision D).restrict (Node.ok_mono (Node.toLaur S _)))
    (p.principalSystemSES D N)

private lemma faceQuot_nat' (E : Sheet C) (w : SPlace K S)
    (u : (A.L N w.val).system D ⟶ (A.L N' w.val).system E)
    (v : (A.M N).systemY D ⟶ (A.M N').systemY E)
    (e : p.systemQuot D N w ≫ v =
      (A.localNarrow w.val).map u ≫ p.systemQuot E N' w) :
    p.faceQuot D N w ≫ ((A.M N).foldY D).map ((A.M N').foldY E) le_rfl v =
      ((A.L N w.val).fold D).map ((A.L N' w.val).fold E) le_rfl u ≫ p.faceQuot E N' w := by
  rw [← Fold.map_narrowTo ((A.L N w.val).fold D) ((A.L N' w.val).fold E) (Node.toLaur S (A.down w.val)) le_rfl u]
  unfold faceQuot
  rw [← Fold.map_comp, ← Fold.map_comp]
  exact congrArg _ e

@[reassoc] lemma faceQuot_naturality {N} (f : N ⟶ N') (w : SPlace K S) :
    p.faceQuot D N w ≫ (A.coeffM f).faceMapY D =
      (A.coeffL w.val f).faceMap D ≫ p.faceQuot D N' w :=
  p.faceQuot_nat' D N D w _ _ (p.systemQuot_naturality D f w)

@[reassoc] lemma faceQuot_inc {D} (d : D ≤ E) (N) (w : SPlace K S) :
    p.faceQuot D N w ≫ (A.M N).faceIncY d =
      (A.L N w.val).faceInc d ≫ p.faceQuot E N w :=
  p.faceQuot_nat' D N E w _ _ (p.systemQuot_inc d N w)

/-- Laurent to principal. -/
abbrev quotAt (w : SPlace K S) : A.laurent D J N w.val ⟶ A.principal D J N :=
  (faceCochain (-1) J).map (p.faceQuot D N w)

abbrev quot : A.places D J N ⟶ A.principal D J N :=
  (A.placesParts D J N).desc (p.quotAt D J N)

@[reassoc] lemma ι_quot (w : SPlace K S) :
    (A.placesParts D J N).ι w ≫ p.quot D J N = p.quotAt D J N w :=
  (A.placesParts D J N).ι_desc _ _

lemma principalRowSES :
    RowSES (W := fun w : SPlace K S => A.laurent D J N w.val)
      (fun w => A.locAt D J N w.val) (p.quotAt D J N) :=
  (p.principalFaceSES D N).map (faceCochain (-1) J)

lemma principalSES : IsSES (A.loc D J N) (p.quot D J N) :=
  p.principalRowSES D J N (A.placesParts D J N)

@[reassoc] lemma quotAt_naturality {N} (f : N ⟶ N') (w : SPlace K S) :
    p.quotAt D J N w ≫ (A.principalFunctor D J).map f =
      (A.laurentFunctor D J w.val).map f ≫ p.quotAt D J N' w := by
  rw [principalFunctor_map, laurentFunctor_map]
  unfold quotAt Route.complexMap Route.complexMapY
  rw [← Functor.map_comp, faceQuot_naturality, Functor.map_comp]

@[reassoc] lemma quot_naturality {N} (f : N ⟶ N') :
    p.quot D J N ≫ (A.principalFunctor D J).map f =
      (A.placesFunctor D J).map f ≫ p.quot D J N' :=
  (A.placesParts D J N).ι_ext fun w => by
    rw [ι_quot_assoc, ι_placesMap_assoc, ι_quot, quotAt_naturality]

@[reassoc] lemma quotAt_inc {D} (d : D ≤ E) (J N) (w : SPlace K S) :
    p.quotAt D J N w ≫ (A.M N).complexIncY d J =
      (A.L N w.val).complexInc d J ≫ p.quotAt E J N w := by
  unfold quotAt Station.complexInc Station.complexIncY
  rw [← Functor.map_comp, faceQuot_inc, Functor.map_comp]

@[reassoc] lemma quot_inc {D} (d : D ≤ E) (J N) :
    p.quot D J N ≫ (A.M N).complexIncY d J =
      A.placesInc d J N ≫ p.quot E J N :=
  (A.placesParts D J N).ι_ext fun w => by
    rw [ι_quot_assoc, ι_placesInc_assoc, ι_quot, quotAt_inc]

@[reassoc] lemma quotAt_omit {I J : Finset ℝ} (h : I ⊆ J) (N) (w : SPlace K S) :
    p.quotAt D J N w ≫ (A.M N).omitY D h =
      (A.L N w.val).omit D h ≫ p.quotAt D I N w :=
  (faceRes (-1) h).naturality (p.faceQuot D N w)

@[reassoc] lemma quot_omit {I J : Finset ℝ} (h : I ⊆ J) (N) :
    p.quot D J N ≫ (A.M N).omitY D h =
      A.placesOmit D h N ≫ p.quot D I N :=
  (A.placesParts D J N).ι_ext fun w => by
    rw [ι_quot_assoc, ι_placesOmit_assoc, ι_quot, quotAt_omit]

end Partitions
end Atlas

namespace rational

variable {S : Finset Nat.Primes} {C : P4.Context} (D : Sheet C)
    (N : FRep (GalS ℚ S)) (v : SPlace ℚ S) (a : Wheel C (.glob S))

lemma locRoute_systemMap_app (w : Place ℚ) :
    (((rational S).locRoute N w).systemMap D).app a =
      (move (a := a) (b := a.up (Node.toLaur S w)) (le_refl D) (Node.toLaur S w) le_rfl).app N.ab := by
  refine (((rational S).locRoute_matched N w).systemMap_app rfl rfl D a).trans ?_
  rw [Atlas.locRoute_ab, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

lemma sheetPick_app :
    ((rational_partitions S).sheetPick D N v).app a = 𝟙 _ := by
  refine (((rational S).locRoute_matched N v.val).app_force rfl rfl
    ((D.venue (.laur v.val)).widenFlow (Node.toLaur S v.val)) a).trans ?_
  rw [Atlas.locRoute_ab, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

lemma ofDock_app : ((rational S).ofDock D N v).app a = (D.quot a v).app N.ab :=
  ((Category.id_comp _).symm.trans
    (((rational S).M N).transport.π_flow (D.quotFlow v) a)).trans (Category.comp_id _)

lemma systemQuot_app :
    ((rational_partitions S).systemQuot D N v).app a = (D.quot a v).app N.ab := by
  have e := NatTrans.congr_app (((rational_partitions S).sheetSplit D N).incl_proj v) a
  rw [NatTrans.comp_app, sheetPick_app, Category.comp_id, NatTrans.id_app] at e
  rw [Atlas.Partitions.systemQuot, NatTrans.comp_app, e, Category.id_comp]
  exact ofDock_app D N v a

@[reassoc] lemma locRoute_faceMap_proj (w : Place ℚ) (s) (ha : s ⊆ a.val.face) :
    (((rational S).locRoute N w).faceMap D).app s ≫
      ((rational S).L N w).proj D (a.up (Node.toLaur S w)) ha =
    ((rational S).M N).proj D a ha ≫
      Pro.const.map ((move (a := a) (b := a.up (Node.toLaur S w))
        (le_refl D) (Node.toLaur S w) le_rfl).app N.ab) :=
  (((rational S).locRoute N w).faceMap_proj D s a ha).trans
    (congrArg (fun f => ((rational S).M N).proj D a ha ≫ Pro.const.map f)
      (locRoute_systemMap_app D N a w))

@[reassoc] lemma faceQuot_proj (s) (ha : s ⊆ a.val.face) :
    ((rational_partitions S).faceQuot D N v).app s ≫ ((rational S).M N).projY D a ha =
      ((rational S).L N v.val).proj D (a.up (Node.toLaur S v.val)) ha ≫
        Pro.const.map ((D.quot a v).app N.ab) :=
  ((rational_partitions S).faceQuot_proj D N v s a ha).trans
    (congrArg (fun f => ((rational S).L N v.val).proj D (a.up (Node.toLaur S v.val)) ha ≫ Pro.const.map f)
      (systemQuot_app D N v a))

end rational

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
