module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Principal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold.FoldRows


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Formal SharedCat

open Common

variable {C : P4.Context} {S : Finset Nat.Primes}

namespace Sheet
variable (D : Sheet C)

abbrev localVenueTag (v : SPlace ℚ S) : VenueTag (incl C) (D.localVenue v) :=
  (D.venueTag _).narrowTo (Node.toLaur S v.val)

abbrev localVenueC (c : Child) (v : SPlace ℚ S) :=
  (D.venueC c (.laur v.val)).narrowTo (Node.toLaur S v.val)

abbrev localFlowC (c : Child) (v : SPlace ℚ S) :
    (D.venueC c (.glob S)).Flow (D.localVenueC c v) :=
  (D.flowC c (Node.toLaur S v.val)).narrowTo le_rfl

theorem quotFlow_maps (v : SPlace ℚ S) :
    (D.localVenueTag v).Maps (D.venueYTag S) (D.quotFlow v) :=
  fun a M => D.quot_maps a v M

abbrev quotFlowC (c : Child) (v : SPlace ℚ S) :
    (D.localVenueC c v).Flow (D.venueYC c S) :=
  (D.quotFlow_maps v).child c

end Sheet
end BSD.P3.Raw

namespace BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits Raw

variable {B : Type*} [Category* B] [Abelian B] {n m : Node} {live : Set ℝ}

abbrev FTag.onNarrow {X : m.Site live ⥤ B} (t : FTag X) (h : n ≤ m) :
    FTag ((narrow h).obj X) where
  child c := (narrow h).obj (t.child c)
  kb := (narrow h).map t.kb
  ba := (narrow h).map t.ba
  bf := (narrow h).map t.bf
  ses := .of_app fun a => t.ses.app (upSite h a)
  mono := (NatTrans.mono_iff_mono_app _).mpr fun a => (t.app (upSite h a)).mono

end BSD.P3.Formal

namespace BSD.P3.Raw.Atlas

open Common _root_.CategoryTheory CategoryTheory Limits Formal SharedCat

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {A : Atlas K S}
    (p : A.Partitions)
    (c : Child)
    {C : P4.Context} (D : Sheet C)
    (J : Finset ℝ)
    (N : FRep (GalS K S))

variable (A)

abbrev sheetDockC (v : SPlace ℚ S) :=
  A.dock (fun v => D.venueC c (.laur v)) N v.val

abbrev sheetDockTag (v : SPlace ℚ S) : Tags (incl C) (A.sheetDock D N v) :=
  (D.localVenueTag v).system (A.M N).transport

abbrev toDockC (v : SPlace ℚ S) : (A.M N).systemC c D ⟶ A.sheetDockC c D N v :=
  (A.M N).transport.flow (D.localFlowC c v)

abbrev ofDockC (v : SPlace ℚ S) : A.sheetDockC c D N v ⟶ (A.M N).systemYC c D :=
  (A.M N).transport.flow (D.quotFlowC c v)

theorem ofDock_relates (v : SPlace ℚ S) :
    (A.sheetDockTag D N v).Relates ((A.M N).systemYTag D)
      (Functor.whiskerRight (A.ofDock D N v) (incl C))
      (fun c => A.ofDockC c D N v) :=
  .of_app fun a => (D.quotFlow_maps v).relates.app (.id (A.M N).transport) a

theorem dockSESC : RowSES (A.toDockC c D N) (A.ofDockC c D N) :=
  (A.M N).transport.flow_ses _ _ fun a => D.principalSES_child a N.ab c

abbrev localSystemC (w : Place K) :=
  (narrow (Node.toLaur S (A.down w))).obj ((A.L N w).systemC c D)

abbrev localSystemTag (w : Place K) : Tags (incl C) (A.localSystem D N w) :=
  ((A.L N w).systemTag D).onNarrow (Node.toLaur S (A.down w))

variable {A}
namespace Partitions

abbrev sheetPickC (w) : A.sheetDockC c D N (p.dest w) ⟶ A.localSystemC c D N w.val :=
  A.pick (fun v => D.venueC c (.laur v)) N w.val

theorem sheetPick_relates (w) :
    (A.sheetDockTag D N (p.dest w)).Relates (A.localSystemTag D N w.val)
      (Functor.whiskerRight (p.sheetPick D N w) (incl C))
      (fun c => p.sheetPickC c D N w) :=
  .of_app fun a =>
    (VenueTag.Relates.widen (D.venueTag _) (Node.toLaur S (A.down w.val))).app
      (A.locRoute N w.val).transport a

theorem sheetSplitC : SplitsOver (A.sheetDockC c D N) p.dest (p.sheetPickC c D N) :=
  p.pick_split (fun v => D.venueC c (.laur v)) N

theorem incl_relates (w : SPlace K S) :
    (A.localSystemTag D N w.val).Relates (A.sheetDockTag D N (p.dest w))
      (Functor.whiskerRight ((p.sheetSplit D N).incl w) (incl C))
      (fun c => (p.sheetSplitC c D N).incl w) :=
  FTag.relates_split
    (E := (Functor.whiskeringRight ..).obj (incl C))
    (u := A.sheetDockTag D N)
    (v := fun w : SPlace K S => A.localSystemTag D N w.val)
    (q := fun c => p.sheetPickC c D N)
    (p.sheetSplit D N) (fun c => p.sheetSplitC c D N)
    (p.sheetPick_relates D N) w

theorem toDock_pickC (w : SPlace K S) :
    A.toDockC c D N (p.dest w) ≫ p.sheetPickC c D N w =
      (A.locRoute N w.val).systemMapC c D := by
  unfold toDockC sheetPickC pick Route.systemMapC
  rw [Transport.Hom.flow_systemMap]
  exact congrArg _ (Venue.Flow.ext fun _ _ => Category.comp_id _)

abbrev systemQuotC (w : SPlace K S) :
    A.localSystemC c D N w.val ⟶ (A.M N).systemYC c D :=
  (p.sheetSplitC c D N).incl w ≫ A.ofDockC c D N (p.dest w)

theorem systemQuot_relates (w : SPlace K S) :
    (A.localSystemTag D N w.val).Relates ((A.M N).systemYTag D)
      (Functor.whiskerRight (p.systemQuot D N w) (incl C))
      (fun c => p.systemQuotC c D N w) :=
  ((p.incl_relates D N w).comp (A.ofDock_relates D N _)).congr
    (Functor.whiskerRight_comp ..).symm (fun _ => rfl)

theorem principalSystemSESC :
    RowSES (W := fun w : SPlace K S => A.localSystemC c D N w.val)
      (fun w => (A.locRoute N w.val).systemMapC c D) (p.systemQuotC c D N) := by
  have e := (A.dockSESC c D N).split (p.sheetSplitC c D N)
  simp_rw [p.toDock_pickC] at e
  exact e

abbrev faceQuotC (w : SPlace K S) :
    (A.L N w.val).facesC c D ⟶ (A.M N).facesYC c D :=
  (((A.L N w.val).foldC c D).narrowTo (Node.toLaur S _)).map
    ((A.M N).foldYC c D) le_rfl (p.systemQuotC c D N w)

theorem faceQuot_projC (w : SPlace K S) (s a) (ha : s ⊆ a.val.face) :
    (p.faceQuotC c D N w).app s ≫ (A.M N).projYC c D a ha =
      (A.L N w.val).projC c D (a.up (Node.toLaur S _)) ha ≫
        Pro.const.map ((p.systemQuotC c D N w).app a) :=
  (((A.L N w.val).foldC c D).narrowTo (Node.toLaur S _)).map_proj _ _ _ _ _ _

theorem faceQuot_relates (w : SPlace K S) :
    ((A.L N w.val).facesTag D).Relates ((A.M N).facesYTag D)
      (Functor.whiskerRight (p.faceQuot D N w) (castOut C))
      (fun c => p.faceQuotC c D N w) :=
  ((A.L N w.val).foldTag D).map_of_proj ((A.M N).foldYTag D)
    (Node.toLaur S _) le_rfl _ _
    (p.systemQuot D N w) (fun c => p.systemQuotC c D N w)
    (p.faceQuot_proj D N w) (fun c => p.faceQuot_projC c D N w)
    ((p.systemQuot_relates D N w).app)

theorem principalFaceSESC :
    RowSES (W := fun w : SPlace K S => (A.L N w.val).facesC c D)
      (fun w => (A.locRoute N w.val).faceMapC c D) (p.faceQuotC c D N) :=
  ((A.M N).foldC c D).rowSES ((A.M N).foldYC c D)
    (W := fun w : SPlace K S => A.localSystemC c D N w.val)
    (fun w => ((A.L N w.val).foldC c D).narrowTo (Node.toLaur S _))
    ((A.M N).regularC c D)
    (fun w => ((A.L N w.val).subdivisionC c D).restrict (Node.ok_mono (Node.toLaur S _)))
    (p.principalSystemSESC c D N)

/-- Component to the principal complex. -/
abbrev quotAtWeak (w : SPlace K S) :
    (A.L N w.val).complexC c D J ⟶ (A.M N).complexYC c D J :=
  (faceCochain (-1) J).map (p.faceQuotC c D N w)

theorem principalRowSESWeak :
    RowSES (W := fun w : SPlace K S => (A.L N w.val).complexC c D J)
      (fun w => (A.locRoute N w.val).complexMapC c D J)
      (p.quotAtWeak c D J N) :=
  (p.principalFaceSESC c D N).map (faceCochain (-1) J)

theorem quotAtWeak_relates (w : SPlace K S) :
    ((A.L N w.val).complexTag D J).Relates ((A.M N).complexYTag D J)
      (((castOut C).mapHomologicalComplex _).map (p.quotAt D J N w))
      (fun c => p.quotAtWeak c D J N w) :=
  (p.faceQuot_relates D N w).faces (-1) J

theorem quotAtWeak_naturality {N} {N' : FRep (GalS K S)} (f : N ⟶ N') (w : SPlace K S) :
    p.quotAtWeak c D J N w ≫ (A.coeffM f).complexMapYC c D J =
      (A.coeffL w.val f).complexMapC c D J ≫ p.quotAtWeak c D J N' w :=
  ((p.quotAtWeak_relates D J N w).compMap
    ((A.coeffM f).complexMapY_relates D J)).uniqueMap
      (((A.coeffL w.val f).complexMap_relates D J).compMap (p.quotAtWeak_relates D J N' w))
      (p.quotAt_naturality D J f w) c

theorem quotAtWeak_omit {I J : Finset ℝ} (h : I ⊆ J) (N) (w : SPlace K S) :
    p.quotAtWeak c D J N w ≫ (A.M N).omitYC c D h =
      (A.L N w.val).omitC c D h ≫ p.quotAtWeak c D I N w :=
  (faceRes (-1) h).naturality _

end Partitions
end BSD.P3.Raw.Atlas

end OAI.NumberTheory.BirchSwinnertonDyer
