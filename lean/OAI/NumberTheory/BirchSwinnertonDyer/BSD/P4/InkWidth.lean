module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.InkFlag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PairItinerary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Jewel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Reef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.LongAccess

/-!
# Enlarging supported lanes

First enlargement in supported coefficients, compatible with
coefficient actions. `longY_valid` assembles the estimates for the
itinerary in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Ticket`.
-/

@[expose] public noncomputable section

-- Reducibility tweaks in this file for elaboration efficiency:
-- costless composition on objects; avoid unfolding deep arrows.

namespace OAI.NumberTheory.BirchSwinnertonDyer

attribute [local irreducible] BSD.Depth.Mat.comp BSD.P4.OpenPort.flashMap

namespace BSD.P4.OpenPort.Panorama

open _root_.CategoryTheory CategoryTheory Depth P3.Paired Invariant Rope P5.Windows LaneExtension

variable {B : Basin} {d : Port} {n : ℤ} (p : Panorama B d n)

@[instance_reducible]
def carPM (i : Center n) : Entries d.S ⥤ InkPM B.toContext where
  obj U := ⟨_, p.stone_over U i⟩
  map f := InkPM.lift (p.ration_ink f i)
  map_id U := InkPM.hom_ext (p.ration_id U i)
  map_comp f g := InkPM.hom_ext (p.ration_comp f g i)

instance (i : Center n) : (p.carPM i).Additive where
  map_add {_ _ f g} := InkPM.hom_ext (p.ration_add f g i)

abbrev car (i : Center n) := p.carPM i ⋙ InkPM.lamp _

section

variable {U V : Entries d.S} (f : U ⟶ V) (i : Center n)

abbrev deckPM (B : Basin) (f : U ⟶ V) (i : Center n) :
    cratePM B d U n i ⟶ cratePM B d V n i :=
  (InkPM.coeff (d.fleet B) f).app _

private theorem deck_ι :
    (InkPM.lamp _).map (deckPM B f i) ≫ (hold B d V n).ι i =
      (hold B d U n).ι i ≫ (wire (cargo B d) n).map f :=
  ((cargo_inter B d f).give n i).symm

private theorem π_deck :
    (hold B d U n).π i ≫ (InkPM.lamp _).map (deckPM B f i) =
      (wire (cargo B d) n).map f ≫ (hold B d V n).π i :=
  (cargo_inter B d f).take n i

abbrev upPM (U : Entries d.S) (i : Center n) :
    cratePM B d U n i ⟶ (p.carPM i).obj U := InkPM.lift (p.up_ink U i)

abbrev downPM (U : Entries d.S) (i : Center n) :
    (p.carPM i).obj U ⟶ cratePM B d U n i := InkPM.lift (p.down_ink U i)

private theorem up_map :
    p.upPM U i ≫ (p.carPM i).map f = deckPM B f i ≫ p.upPM V i :=
  InkPM.hom_ext (p.up_naturality f i)

private theorem map_down :
    (p.carPM i).map f ≫ p.downPM V i = p.downPM U i ≫ deckPM B f i :=
  InkPM.hom_ext (p.down_naturality f i).symm

private theorem retract (U : Entries d.S) :
    p.upPM U i ≫ p.downPM U i = 𝟙 _ :=
  InkPM.hom_ext (p.up_down U i)

@[instance_reducible]
def addSeat : wire (cargo B d) n ⟶ p.car i where
  app U := (hold B d U n).π i ≫ (InkPM.lamp _).map (p.upPM U i)
  naturality _ _ f := by
    rw [← Category.assoc, ← π_deck,Category.assoc,Category.assoc,
      ← Functor.map_comp,← up_map,Functor.map_comp,Functor.comp_map]

@[instance_reducible]
def exitSeat : p.car i ⟶ wire (cargo B d) n where
  app U := (InkPM.lamp _).map (p.downPM U i) ≫ (hold B d U n).ι i
  naturality _ _ f := by
    rw [← Category.assoc,Functor.comp_map,← Functor.map_comp,map_down,Functor.map_comp,
      Category.assoc,deck_ι,Category.assoc]

end

private theorem plus_deck {U : Entries d.S} (f : U ⟶ U) (i : Center n) :
    PinnedPlus ((InkPM.lamp _).map (deckPM B f i)) :=
  .of_map (InkCat.U_preserves _) (InkCat.entU_reflects _)
    ((d.cove B).plus_pmYCoeff f ((d.setting B).cell n i))

private theorem plusHull {U : Entries d.S} (f : U ⟶ U) :
    PinnedPlus ((wire (cargo B d) n).map f) := by
  rw [← Category.id_comp ((wire ..).map f),
    ← show _ = 𝟙 ((wire (cargo B d) n).obj U) from (hold B d U n).total,Preadditive.sum_comp]
  refine PinnedPlus.sum fun i _ => ?_
  rw [Category.assoc,← deck_ι]
  exact (PinnedPlus.π _ i).comp ((plus_deck f i).comp (PinnedPlus.ι _ i))

/-- Enlargement of the long recurrence, with pinned arrows and all-budget pinned
coefficient endomorphisms. -/
abbrev extend : LaneExtension (cargo B d) n (Center n) where
  car i := ⟨p.car i,inferInstanceAs (p.car i).Additive⟩
  s := p.addSeat
  r := p.exitSeat
  total U := by
    unfold addSeat exitSeat
    refine Eq.trans ?_ (hold B d U n).total
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Category.assoc,← Category.assoc ((InkPM.lamp _).map _),← Functor.map_comp,
      retract, (InkPM.lamp _).map_id, Category.id_comp]
  pin_s U i := (PinnedPlus.π _ i).toPinned.comp
    (.of_map (InkCat.U_preserves _) (InkCat.entU_reflects _) (p.pinned_up U i))
  pin_r U i := Pinned.comp
    (.of_map (InkCat.U_preserves _) (InkCat.entU_reflects _) (p.pinned_down U i))
    (PinnedPlus.ι _ i).toPinned
  plus f i := .of_map (InkCat.U_preserves _) (InkCat.entU_reflects _) (p.plus_ration f i)
  plus_wire f := by exact plusHull f

private theorem row (U : Entries d.S) (i j : Center n) :
    (p.exitSeat i).app U ≫ cargoShift B d U n ≫ (p.addSeat j).app U = p.inkEntry U i j := by
  rw [exitSeat,addSeat,Category.assoc, ← Category.assoc (cargoShift ..),
    ← Category.assoc ((hold ..).ι _), cargo_corner, ← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem enlarge_eq (U : Entries d.S) :
    (p.extend.grow U).enlarge (PairItinerary.pivotShift (cargo B d) U n) = p.vista U :=
  p.extend.enlarge_eq U _ _ (p.row U)

end BSD.P4.OpenPort.Panorama

/-!
# Using long-window estimates in invariant coefficients
-/

namespace BSD.P4.Invariant

open Common _root_.CategoryTheory CategoryTheory Depth P3.Vol OpenPort Relative P5.Windows PairItinerary

open scoped TensorProduct

variable {I : Type*} {B : Basin} {Y : Primary}
variable (p : I → Ports Y) (n : I → ℤ)
variable (b : I → ℂ ⊗[ℤ] (Y.obj ⟶ Y.obj)) (hb : ∀ i, tcomp (b i) (b i) = b i)

variable (coach : Nonempty (Coach Ban.rank (fun i => (p i).val.T) (fun i => |(n i : ℝ)|)
  (fun i => (InkCat.entU _).map (cargoShift B (p i).val (p i).entry (n i)))))
variable (pan : ∀ i, Panorama B (p i).val (n i))
variable (bonus : Bonus InkCat.rank (fun i => (p i).val.T) (fun i => |(n i : ℝ)|)
  (fun i => (pan i).vista (p i).entry))

include hb coach bonus

/-- Given Coach and panorama bonus, itineraries in the supported cost category. -/
theorem ink_valid :
    Valid InkCat.rank (fun i => (p i).val.T) (fun i => |(n i : ℝ)|)
      (fun i => cargo B (p i).val) (fun i => (p i).entry) n b := by
  refine valid (Nonempty.map (Coach.reflect (s := Ban.rank)
    (InkCat.U_preserves _) (fun _ => rfl)) coach)
    (fun i => (pan i).extend.mask (p i).entry (b i) (hb i))
    (fun i => (pan i).extend.grow (p i).entry) ?_
    (fun i => (pan i).extend.spin (p i).entry (b i))
    (fun i => (pan i).extend.wide (p i).entry (b i) (hb i))
  rewrite [funext (fun i => (pan i).enlarge_eq (p i).entry)]
  exact bonus

/-- Hence itineraries on invariant coefficients. -/
theorem longY_valid (d : I → Datum B) :
    Valid Ban.rank (fun i => (p i).val.T) (fun i => |(n i : ℝ)|)
      (fun i => longYAdd (d i) (p i).val) (fun i => (p i).entry) n b := by
  have e : (fun i => longYAdd (d i) (p i).val) =
      fun i => pairAdd (cargo B (p i).val) (InkCat.entMinors (d i)) := by
    funext i
    exact longYAdd_eq ..
  rewrite [e]
  exact (ink_valid p n b hb coach pan bonus).map (P := fun i => InkCat.minors (d i))
    (fun i => InkCat.minors_preserves _) (fun i => InkCat.minors_cost _) (fun i => InkCat.minors_rank _)

end BSD.P4.Invariant

end OAI.NumberTheory.BirchSwinnertonDyer
