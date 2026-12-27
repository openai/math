module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Split.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.FacesBridge

/-!
# Through augmentation: CellBox and port
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open BSD.P4.Snake Category _root_.HomologicalComplex HomologicalComplex
namespace BSD.P4.Maneuver
open BiAdd Cell
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v k l r s
variable {ι T : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {S : Scene ι T} {I J : Finset ι}
  {A B D : Room.{u,v,k,l,r,s}}

namespace Room
variable (A) (X : PosSys S A.Ch I)

/-- The positive model base map. -/
abbrev day :
    A.view X.tuple 0 ⟶ (fan I).total (A.picture X 0) :=
  X.aug (A.readout 0)

lemma peel_day : peel (fan I) A.O X.beam = A.day X := by
  ext n
  refine totalπ_ext _ _ fun q i hi => ?_
  rw [peel, comp_f, assoc, totalIso_hom_totalπ]
  change A.O.map (X.beam.f n) ≫ A.O.map _ = _
  rw [← A.O.map_comp]
  by_cases h : n = q
  · cases h
    erw [X.aug_π _ _ i (by omega), X.aug_π _ _ i (by omega)]
    rfl
  · erw [X.aug_π_zero _ _ _ _ h, A.O.map_zero, X.aug_π_zero _ _ _ _ h]

lemma day_qi : QuasiIso (A.day X) := by
  have k : QuasiIso (peel (fan I) A.O X.beam) := by
    unfold peel
    have := X.beam_qi
    have : QuasiIso ((cc A.O).map X.beam) := by infer_instance
    infer_instance
  erw [← A.peel_day]
  exact k

abbrev port (s : J ⊆ I) :
    Port (A.day X) (A.see.map ((X.res s).hom.app 0)) (A.day (X.sub s)) where
  idx := subfan s
  degree := fun _ => rfl
  comp := fun _ => Iso.refl _
  res := X.totalRes (A.readout 0) s
  proj i n q := by
    erw [X.totalRes_π, Iso.refl_hom, id_f, comp_id]
  comm := X.res_aug (A.readout 0) s

abbrev ray (i : Faces I) : A.view X.tuple 0 ⟶ (A.picture X 0).obj i :=
  (A.readout 0).map (X.strand i)

@[reassoc] lemma day_ray (n) (i : Faces I) (h : (fan I).deg i = 0) :
    (A.day X).f n ≫ (fan I).totalπ (A.picture X 0) n n i = (A.ray X i).f n :=
  X.aug_π _ _ _ h

@[reassoc] lemma day_zero {n q} (i : Faces I) (h : n ≠ q) :
    (A.day X).f n ≫ (fan I).totalπ (A.picture X 0) n q i = 0 :=
  X.aug_π_zero _ _ _ _ h

end Room

namespace Socket

variable (m : Socket T A B D)
variable {X : PosSys S A.Ch I} {Y : Bundle S B.Ch}
  {Z : PosSys S D.Ch I} (g : m.split.Plus X Y Z)

/-- Exteriority on faces, via slot at the apex. -/
abbrev pane (i : Faces I) :
    m.split.Expo (X.faces.obj i) Y.obj (Z.faces.obj i) :=
  (g.v (apex_in i)).slot g.calm (g.active.rays i)

lemma pane_strand (i : Faces I) :
    g.tuple.Leg (m.pane g i) (X.strand i) (Z.strand i) :=
  (Split.Expo.leg_iff _ _ g.calm).mpr (g.bridge.strand i)

lemma pane_leg {i j : Faces I} (f : i ⟶ j) :
    (m.pane g i).Leg (m.pane g j) (X.faces.map f) (Z.faces.map f) :=
  (Split.Expo.leg_iff _ _ g.calm).mpr (g.bridge.faces.hom.naturality f)

lemma pane_edge (i j : Faces I) :
    (m.pane g i).Leg (m.pane g j) ((fan I).edge X.faces i j) ((fan I).edge Z.faces i j) := by
  apply (Split.Expo.leg_iff _ _ g.calm).mpr
  rw [Cell.map_edge, Cell.map_edge]
  exact (fan I).edge_naturality g.bridge.faces.hom i j

variable [fx : ∀ i, CochainLower ((A.picture X 0).obj i)]
  [fy : CochainLower (B.view Y 0)]

abbrev panes : m.F.CellBox (fan I) (A.picture X 0) (B.view Y 0) (D.picture Z 0) :=
  have : ∀ i, CochainLower (A.see.obj ((X.faces.obj i).obj 0)) := fx
  {
    localIso i := m.boxAt (m.pane g i) .zero
    edge i j := by
      unfold Room.picture
      erw [← Cell.map_edge, ← Cell.map_edge]
      exact m.boxAt_leg (m.pane_edge g i j) .zero
  }

variable [CochainLower (A.view X.tuple 0)]

abbrev top : m.F.box (A.view X.tuple 0) (B.view Y 0) ≅ D.view Z.tuple 0 :=
  m.boxAt g.tuple .zero

@[reassoc] lemma ray_top (i) :
    (m.top g).hom ≫ D.ray Z i =
      m.F.boxMap (A.ray X i) (𝟙 _) ≫ ((m.panes g).localIso i).hom := by
  have : CochainLower (A.see.obj ((X.faces.obj i).obj 0)) := fx i
  exact (m.boxAt_leg (m.pane_strand g i) .zero).symm

lemma through :
    Augments (m.panes g) (A.day X) (m.top g).hom (D.day Z) := by
  unfold Augments
  ext n
  apply totalπ_ext
  intro q i hi
  apply boxι_ext
  intro a b h
  rw [comp_f, assoc, comp_f, assoc, boxι_map_assoc]
  by_cases k : n = q
  · cases k
    have hz : (fan I).deg i = 0 := by omega
    rw [(m.panes g).boxι_interchange_totalπ _ _ _ _ i a _ h, CellBox.ι, id_f,
      comp_map_assoc, A.day_ray _ _ i hz, comp_id, D.day_ray _ _ i hz, ← comp_f,
      ray_top, comp_f, boxι_map_assoc, id_f]
  · rw [(m.panes g).boxι_interchange_totalπ _ _ _ _ i (q-b) _ (by omega),
      comp_map_assoc, A.day_zero _ _ (show a ≠ q-b by omega), D.day_zero _ _ k]
    simp

lemma through_via
    {V : T ⥤ D.Ch} (e : m.split.Expo X.tuple.obj Y.obj V) (f : V ⟶ Z.tuple.obj)
    (leg : e.Leg g.tuple (𝟙 _) f) :
    Augments (m.panes g) (A.day X)
      (m.boxAt e .zero).hom (peel (Z := Z.wall) (fan I) D.O (f.app 0 ≫ Z.beam)) := by
  have h := m.boxAt_leg leg .zero
  rw [NatTrans.id_app, A.see.map_id, boxMap_id, id_comp] at h
  unfold Augments
  have f' : peel (Z := Z.wall) (fan I) D.O (f.app 0 ≫ Z.beam) = D.see.map (f.app 0) ≫ D.day Z := by
    erw [← D.peel_day, peel, (cc D.O).map_comp]
    exact assoc ..
  erw [f', ← assoc, ← h]
  exact m.through g

end Socket
namespace Socket
variable (m : Socket T A B D) {X : PosSys S A.Ch I} {Y : NegSys S B.Ch J}
  {G : PGrid S D.Ch I J} (g : m.split.GridX X Y G)

include m in
private lemma via_qi
    {X' : T ⥤ A.Ch} {Y' : T ⥤ B.Ch} {V W : T ⥤ D.Ch}
    {e : m.split.Expo X' Y' V} {d : m.split.Expo X' Y' W} {f : V ⟶ W}
    (leg : e.Leg d (𝟙 _) f) : QuasiIso (f.app 0) := by
  have h := m.raw_leg leg .zero
  rw [NatTrans.id_app, A.see.map_id, BiAdd.map_id, id_comp] at h
  apply cc_reflects_qi D.O
  change QuasiIso (D.see.map _)
  rw [← (Iso.inv_comp_eq _).mpr h]
  infer_instance

include g in
/-- Exchange compatibility gives a quasi-iso by reflection. -/
lemma exchange_qi : QuasiIso (G.exchange.hom.app 0) := by
  exact m.via_qi g.exchange

variable [∀ i, CochainLower ((A.picture X 0).obj i)]
  [CochainLower (B.view Y.tuple 0)] [CochainLower (A.view X.tuple 0)]

lemma through_song :
    Augments (m.panes g.plus) (A.day X)
      (m.boxAt g.minus.tuple.flip .zero).hom (peel (Z := G.swap.base.wall) (fan I) D.O G.song) := by
  exact m.through_via g.plus g.minus.tuple.flip _ g.exchange

end Socket

namespace Merge
variable {X : PosSys S A.Ch I} {Z : PosSys S D.Ch I}
  [∀ i, CochainLower ((A.picture X 0).obj i)] [CochainLower (A.view X.tuple 0)]

section
variable (m : Merge T A B D) {Y : Bundle S B.Ch} (g : m.split.Plus X Y Z)
  [CochainLower (B.view Y 0)]

lemma through :
    Augments (m.forward.panes g) (A.day X)
      (m.stamp g.tuple .zero).hom (D.day Z) := by
  erw [← m.boxAt_stamp]
  exact m.forward.through g

lemma through_peel :
    Augments (m.forward.panes g) (A.day X)
      (m.stamp g.tuple .zero).hom (peel (Z := Z.wall) (fan I) D.O Z.beam) := by
  erw [D.peel_day]
  exact m.through g
end

variable (m : Merge T B A D)

lemma through_left {Y : Bundle S B.Ch} (g : m.split.flip.Plus X Y Z)
    [CochainLower (B.view Y 0)] :
    Augments (m.rev.panes g) (A.day X)
      ((m.F.boxFlip (B.view Y 0) (A.view X.tuple 0)).inv ≫
        (m.stamp g.tuple.flip .zero).hom) (D.day Z) := by
  erw [← m.boxAt_rev]
  exact m.rev.through g

lemma through_down {Y : NegSys S B.Ch J} {G : PGrid S D.Ch I J}
    (g : m.split.flip.GridX X Y G)
    [CochainLower (B.view Y.tuple 0)] :
    Augments (m.rev.panes g.plus) (A.day X)
      ((m.F.boxFlip (B.view Y.tuple 0) (A.view X.tuple 0)).inv ≫
        (m.stamp g.minus.tuple .zero).hom)
      (peel (Z := G.swap.base.wall) (fan I) D.O G.song) := by
  erw [← m.boxAt_rev]
  exact m.rev.through_song g

end Merge
end BSD.P4.Maneuver

end OAI.NumberTheory.BirchSwinnertonDyer
