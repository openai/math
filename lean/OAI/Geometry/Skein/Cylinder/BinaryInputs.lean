import OAI.Geometry.Skein.PhasedTangle.UnaryAndBinary

/-!
Two ordered input sites can be treated interchangeably as a binary pair or as a family indexed by a
two-element type.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {A B C : Site} {s t u : PhasedSite h}

lemma pairSite_ex (z : Bool → Site) : ∃ l r, z = pairedSites l r :=
  ⟨z false, z true, funext (both rfl rfl)⟩

lemma pairAt_ex (z : Bool → PhasedSite h) : ∃ l r, z = pairAt l r :=
  ⟨z false, z true, funext (both rfl rfl)⟩

private theorem out_two {X : Type} (R : Bool → Set X) :
    (⋃ i, R i)ᶜ ⊆ (R false ∪ R true)ᶜ :=
  compl_subset_compl.mpr (union_subset (subset_iUnion _ false) (subset_iUnion _ true))

private theorem all_two {X : Type} (R : Bool → Set X) :
    (⋃ i, R i) ⊆ R false ∪ R true :=
  iUnion_subset (both subset_union_left subset_union_right)

def binaryAt (z : Bool → Site) (f : BinaryPlacement (z false) (z true) C) :
    Insertion (fun i => unphased (z i)) (unphased C) := by
  refine unphasedInsertion (both f.l f.r) ?_ (fun a => f.obj (a false) (a true)) ?_ ?_
  · rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact f.disjointRanges
    · exact f.disjointRanges.symm
    · exact (h rfl).elim
  · exact fun a => both (f.innerL _ _) (f.innerR _ _)
  · exact fun _ _ => (f.outside _ _ _ _).mono (Cylinder.out_two _)

def asBinaryAt (z : Bool → Site) (C : Site) (F : Insertion (fun i => unphased (z i)) (unphased C)) :
    BinaryPlacement (z false) (z true) C where
  l := F.placements false
  r := F.placements true
  disjointRanges := F.disjoint_ranges (by decide)
  obj a b := F.insertRaw (both a b)
  innerL a b := F.pull_insertRaw (both a b) false
  innerR a b := F.pull_insertRaw (both a b) true
  outside a b c d := (F.insertRaw_eq_off (both a b) (both c d)).mono (compl_subset_compl.mpr (Cylinder.all_two _))

lemma binaryAt_as (z : Bool → Site) (C : Site) (F : Insertion (fun i => unphased (z i))
      (unphased C)) :
    binaryAt z (asBinaryAt z C F) = F := by
  obtain ⟨l, r, rfl⟩ := pairSite_ex z
  exact ordinaryBinary_asOrdinaryBinary _ _ _ _

def twoAt (z : Bool → PhasedSite h) (f : BinaryOp (z false) (z true) u) :
    Insertion (fun i => site (z i)) (site u) where
  placements := (binaryAt (fun i => (z i).site) f.underlying).placements
  disjoint_ranges := (binaryAt (fun i => (z i).site) f.underlying).disjoint_ranges
  insertRaw := (binaryAt (fun i => (z i).site) f.underlying).insertRaw
  pull_insertRaw := (binaryAt (fun i => (z i).site) f.underlying).pull_insertRaw
  insertRaw_eq_off := (binaryAt (fun i => (z i).site) f.underlying).insertRaw_eq_off
  gauges _ := 1
  gaugeOn i := by cases i <;> exact .refl
  insert a := decoratedTangle (f.obj (basedTangle (z false) (a false)) (basedTangle (z true) (a true)))
  underlying_insert _ := rfl
  pull_insert a := both
    (Field.ext (f.underlying.innerL _ _) ((div_one _).trans (f.overL _ _)))
    (Field.ext (f.underlying.innerR _ _) ((div_one _).trans (f.overR _ _)))
  insert_eq_off a b _ hx :=
    let h := Cylinder.out_two _ hx
    Fiber.ext (f.underlying.outside _ _ _ _ h) (f.out _ _ _ _ h)

def asTwoAt (z : Bool → PhasedSite h) (u : PhasedSite h) (F : Insertion (fun i => site (z i))
      (site u)) (hg : F.gauges = 1) :
    BinaryOp (z false) (z true) u where
  underlying := asBinaryAt (fun i => (z i).site) _ F.forget
  phaseData a b := transportPhase u (F.insert (both (decoratedTangle a) (decoratedTangle b))) _
    ((F.underlying_insert (both (decoratedTangle a) (decoratedTangle b))).trans (congrArg F.insertRaw
      (show (fun i => (both (X := fun j => DecoratedTangle (site (z j))) (decoratedTangle a) (decoratedTangle b) i).tangle) =
          both a.tangle b.tangle by funext i; cases i <;> rfl)))
  overL a b := by
    have e :=
      congrArg Field.phase (F.pull_insert (both (decoratedTangle a) (decoratedTangle b)) false)
    rw [hg] at e
    exact (div_one _).symm.trans e
  overR a b := by
    have e :=
      congrArg Field.phase (F.pull_insert (both (decoratedTangle a) (decoratedTangle b)) true)
    rw [hg] at e
    exact (div_one _).symm.trans e
  out a b c d _ hy := congrArg Fiber.phase (F.insert_eq_off (both (decoratedTangle a) (decoratedTangle b)) (both (decoratedTangle c) (decoratedTangle d))
    ((compl_subset_compl.mpr (Cylinder.all_two _)) hy))

lemma twoAt_as (z : Bool → PhasedSite h) (u : PhasedSite h)
    (F : Insertion (fun i => site (z i)) (site u)) (hg : F.gauges = 1) :
    twoAt z (asTwoAt z u F hg) = F := by
  obtain ⟨l, r, rfl⟩ := pairAt_ex z
  exact phasedBinary_asPhasedBinary _ _ _ _ hg

end

end OAI.Geometry.Skein.Cylinder
