module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Flight.FlightPad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Layers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum

/-!
# Loads through graph elimination

Suppose, after an additive functor, the map of interest preserves a given
lattice on slots. On the `D` and `Z` parts the lattice plays well with the
pairing, and the arrows used in elimination preserve it. On `F`, **we
may have no such splitting**. Nevertheless the reduced differential and
all maps in the homotopy equivalence preserve the lattices.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive Subobject
open BSD.P3.Paired BSD.P4.Rec

namespace BSD.P4.Graph

variable {C : Type*} [Category C] [Preadditive C]

/-- Flight in slots. -/
structure Hangar (D F X Z S N : Slots C) where
  base : Layers D F X
  plus : Layers X Z S
  core : Layers F Z N
  A : ∀ i, D.lane i ≅ D.lane i
  u : ∀ i, D.lane i ⟶ Z.lane i
  v : ∀ i, Z.lane i ⟶ D.lane i

variable {D F X Z S N : Slots C} (G : Hangar D F X Z S N)

namespace Hangar

@[instance_reducible]
def run : Flight X.lane S.lane N.lane where
  D := D.lane
  F := F.lane
  Z := Z.lane
  base := G.base.lane
  plus := G.plus.lane
  core := G.core.lane
  A := G.A
  u := G.u
  v := G.v

section

variable (i : ℤ)

lemma embed :
    G.run.embed S.sum N.sum i =
      ((G.core.seat i).fst ≫ (G.base.seat i).inr ≫ (G.plus.seat i).inl +
       (G.core.seat i).snd ≫ (G.plus.seat i).inr) +
      (G.core.seat i).snd ≫ (Z.sum i).fst ≫ G.v _ ≫ (D.sum i).inl ≫
        (G.base.seat i).inl ≫ (G.plus.seat i).inl := by
  rw [Layers.seat_fst, Layers.seat_snd, Layers.seat_inr, Layers.seat_inr,
    Layers.seat_inl, Layers.seat_inl]
  apply (N.sum i).hom_ext' <;> simp [Flight.embed]
  · change ((G.run.both _).inr + G.run.upper _ ≫ (G.run.both _).inl) ≫ _ = _
    simp [Flight.both, Flight.upper, SumFrame.assoc_inr, SumFrame.assoc_inl, BinSum.desc, run]
  · change (G.run.both _).inr ≫ _ = _
    simp [Flight.both, SumFrame.assoc_inr, BinSum.desc, run]

lemma drop :
    G.run.drop S.sum N.sum i =
      ((G.plus.seat i).fst ≫ (G.base.seat i).snd ≫ (G.core.seat i).inl +
       (G.plus.seat i).snd ≫ (G.core.seat i).inr) -
      (G.plus.seat i).fst ≫ (G.base.seat i).fst ≫ (D.sum i).snd ≫
        G.u _ ≫ (Z.sum i).inr ≫ (G.core.seat i).inr := by
  simp only [Layers.seat_fst, Layers.seat_snd, Layers.seat_inr, Layers.seat_inl]
  apply (N.sum i).hom_ext <;> simp [Flight.drop]
  · change _ ≫ (G.run.both _).snd = _
    simp [Flight.both, SumFrame.assoc_snd, BinSum.lift, run]
  · change _ ≫ ((G.run.both _).snd - (G.run.both _).fst ≫ G.run.lower _) = _
    simp [Flight.both, Flight.lower, SumFrame.assoc_snd, SumFrame.assoc_fst, BinSum.lift, run]

lemma h :
    G.run.h S.sum i =
      ((G.plus.seat (i+1)).fst ≫ (G.base.seat (i+1)).fst ≫ πecho D.sum i -
        (G.plus.seat (i+1)).snd ≫ πecho Z.sum i ≫ G.v i) ≫
      (G.A i).inv ≫
      ((D.sum i).inr ≫ (G.base.seat i).inl ≫ (G.plus.seat i).inl +
        G.u i ≫ (Z.sum i).inr ≫ (G.plus.seat i).inr) := by
  have l :
      πecho S.sum i ≫ (G.run.echo i).fst =
        (G.plus.seat (i+1)).fst ≫ (G.base.seat (i+1)).fst ≫ πecho D.sum i -
        (G.plus.seat (i+1)).snd ≫ πecho Z.sum i ≫ G.v i := by
    rw [Flight.echo_fst]
    simp [Layers.seat_fst, Layers.seat_snd, BinSum.desc, run, sub_eq_add_neg]
  have r :
      (G.run.head i).inl ≫ (S.sum i).inr =
        (D.sum i).inr ≫ (G.base.seat i).inl ≫ (G.plus.seat i).inl +
        G.u i ≫ (Z.sum i).inr ≫ (G.plus.seat i).inr := by
    rw [Flight.head_inl]
    simp [Layers.seat_inl, Layers.seat_inr, BinSum.lift, run]
  rw [← l, ← r, Flight.h_def, πecho, assoc, assoc]
  rfl

end

variable (x : Blocks X.lane)

lemma first_h (hx : IsDiff x) (i : ℤ) :
    (G.run.first x X.sum S.sum hx).h i =
      (G.plus.seat (i+1)).snd ≫ πecho Z.sum i ≫ (Z.sum i).inr ≫
        (G.plus.seat i).inr := by
  rw [Layers.seat_inr, Layers.seat_snd, Slots.inr_dia, Slots.dia_πecho_assoc]
  rw [Flight.first_h, πecho, assoc]
  rfl

lemma stable_d (i : ℤ) :
    (G.run.stable x).d S.sum i =
      (G.plus.seat i).fst ≫ x.d X.sum i ≫ (G.plus.seat (i+1)).inl +
      (G.plus.seat i).snd ≫ Z.d0 i ≫ (G.plus.seat (i+1)).inr := by
  rw [G.run.stable_d x X.sum, Layers.seat_snd, Layers.seat_inr, Slots.d0_eq,
    assoc, Slots.dia_snd_assoc, echo, assoc, Slots.inl_dia]
  rfl

end Hangar

variable {R : Type*} [Category R] [Abelian R] (J : C ⥤ R)

def BoundTo {A B : C} (f : A ⟶ B) (U : Subobject (J.obj A)) (V : Subobject (J.obj B)) : Prop :=
  MapsTo (J.map f) U V

namespace BoundTo

variable {J} {A B T : C} {U : Subobject (J.obj A)} {V : Subobject (J.obj B)}
  {W : Subobject (J.obj T)} {f f' : A ⟶ B} {g : B ⟶ T}

omit [Preadditive C] in
lemma factors (h : BoundTo J f U V) : V.Factors (U.arrow ≫ J.map f) :=
  MapsTo.factors h

omit [Preadditive C] in
lemma comp (h : BoundTo J f U V) (k : BoundTo J g V W) : BoundTo J (f ≫ g) U W := by
  rw [BoundTo, J.map_comp]
  exact MapsTo.comp h k

variable [J.Additive]

lemma add (h : BoundTo J f U V) (k : BoundTo J f' U V) : BoundTo J (f + f') U V := by
  rw [BoundTo, J.map_add]
  exact MapsTo.add h k

lemma sub (h : BoundTo J f U V) (k : BoundTo J f' U V) : BoundTo J (f - f') U V := by
  rw [BoundTo, J.map_sub]
  exact MapsTo.sub h k

end BoundTo

/-- Slot load. -/
abbrev Load (D : Slots C) := ∀ i, Subobject (J.obj (D.term i))

/-- Slot load compatible with a lane one. -/
structure FitLoad (D : Slots C) where
  lane : ∀ i, Subobject (J.obj (D.lane i))
  load : Load J D
  fst : ∀ i, BoundTo J (D.sum i).fst (load i) (lane _)
  snd : ∀ i, BoundTo J (D.sum i).snd (load i) (lane _)
  inl : ∀ i, BoundTo J (D.sum i).inl (lane _) (load i)
  inr : ∀ i, BoundTo J (D.sum i).inr (lane _) (load i)

namespace FitLoad

variable {J} (d : FitLoad J D)

lemma cast {i j : ℤ} (e : i = j) :
    BoundTo J (eqToHom (congrArg D.lane e)) (d.lane i) (d.lane j) := by
  subst e
  rw [eqToHom_refl, BoundTo, J.map_id]
  exact MapsTo.id _

lemma πecho (i : ℤ) : BoundTo J (πecho D.sum i) (d.load (i+1)) (d.lane i) :=
  (d.fst (i+1)).comp (d.cast (add_sub_cancel_right ..))

lemma d0 (i : ℤ) : BoundTo J (D.d0 i) (d.load i) (d.load (i+1)) := by
  rw [Slots.d0_eq]
  exact (d.snd i).comp ((d.cast (add_sub_cancel_right ..).symm).comp (d.inl (i+1)))

end FitLoad

structure FitPair (L : Layers D F X) (d : Load J D) (f : Load J F) (x : Load J X) :
    Prop where
  fst : ∀ i, BoundTo J (L.seat i).fst (x i) (d i)
  snd : ∀ i, BoundTo J (L.seat i).snd (x i) (f i)
  inl : ∀ i, BoundTo J (L.seat i).inl (d i) (x i)
  inr : ∀ i, BoundTo J (L.seat i).inr (f i) (x i)

variable [J.Additive]

def combine (L : Layers D F X) (d : Load J D) (f : Load J F) : Load J X :=
  fun i => (((L.image J).seat i).bin.subobj (d i) (f i))

lemma combine_fit (L : Layers D F X) (d : Load J D) (f : Load J F) :
    FitPair J L d f (combine J L d f) := by
  constructor <;> intro i <;> rw [combine, ← Layers.image_seat]
  · exact ((L.seat i).image J).bin.mapsTo_fst ..
  · exact ((L.seat i).image J).bin.mapsTo_snd ..
  · exact ((L.seat i).image J).bin.mapsTo_inl ..
  · exact ((L.seat i).image J).bin.mapsTo_inr ..

namespace Hangar

structure Cargo where
  d : FitLoad J D
  z : FitLoad J Z
  f : Load J F
  A : ∀ i, BoundTo J (G.A i).inv (d.lane i) (d.lane i)
  u : ∀ i, BoundTo J (G.u i) (d.lane i) (z.lane i)
  v : ∀ i, BoundTo J (G.v i) (z.lane i) (d.lane i)

namespace Cargo

variable {G J} (c : G.Cargo J)

def start : Load J X := combine J G.base c.d.load c.f

def mid : Load J S := combine J G.plus c.start c.z.load

def exit : Load J N := combine J G.core c.f c.z.load

lemma base : FitPair J G.base c.d.load c.f c.start := combine_fit ..

lemma plus : FitPair J G.plus c.start c.z.load c.mid := combine_fit ..

lemma core : FitPair J G.core c.f c.z.load c.exit := combine_fit ..

lemma embed (i : ℤ) : BoundTo J (G.run.embed S.sum N.sum i) (c.exit i) (c.mid i) := by
  rw [G.embed]
  have k := (c.base.inr i).comp (c.plus.inl i)
  have m := (c.core.snd i).comp (c.plus.inr i)
  have n := (c.d.inl i).comp ((c.base.inl i).comp (c.plus.inl i))
  exact (((c.core.fst i).comp k).add m).add ((c.core.snd i).comp
    ((c.z.fst i).comp ((c.v _).comp n)))

lemma drop (i : ℤ) : BoundTo J (G.run.drop S.sum N.sum i) (c.mid i) (c.exit i) := by
  rw [G.drop]
  have k := (c.base.snd i).comp (c.core.inl i)
  have m := (c.plus.snd i).comp (c.core.inr i)
  have n := (c.u i).comp ((c.z.inr i).comp (c.core.inr i))
  exact (((c.plus.fst i).comp k).add m).sub ((c.plus.fst i).comp
    ((c.base.fst i).comp ((c.d.snd i).comp n)))

lemma h (i : ℤ) : BoundTo J (G.run.h S.sum i) (c.mid (i+1)) (c.mid i) := by
  rw [G.h]
  have a := (c.plus.fst _).comp ((c.base.fst _).comp (c.d.πecho i))
  have b := (c.plus.snd _).comp ((c.z.πecho i).comp (c.v i))
  have e := (c.d.inr i).comp ((c.base.inl i).comp (c.plus.inl i))
  have f := (c.u i).comp ((c.z.inr i).comp (c.plus.inr i))
  exact (a.sub b).comp ((c.A i).comp (e.add f))

variable (x : Blocks X.lane) (hx : IsDiff x) (g : G.run.Fits x)

lemma first_q (i : ℤ) :
    BoundTo J ((G.run.first x X.sum S.sum hx).q i) (c.mid i) (c.start i) := by
  rw [Flight.first_q]
  exact c.plus.fst i

lemma first_j (i : ℤ) :
    BoundTo J ((G.run.first x X.sum S.sum hx).j i) (c.start i) (c.mid i) := by
  rw [Flight.first_j]
  exact c.plus.inl i

lemma first_h (i : ℤ) :
    BoundTo J ((G.run.first x X.sum S.sum hx).h i) (c.mid (i+1)) (c.mid i) := by
  rw [G.first_h]
  exact (c.plus.snd _).comp ((c.z.πecho i).comp ((c.z.inr i).comp (c.plus.inr i)))

variable {x} (hx' : Stable (mapUp J (x.d X.sum)) c.start)
include hx'

lemma stable_d (i : ℤ) :
    BoundTo J ((G.run.stable x).d S.sum i) (c.mid i) (c.mid (i+1)) := by
  rw [G.stable_d]
  have k : BoundTo J (x.d X.sum i) (c.start i) (c.start (i+1)) :=
    mapsTo_iff_factors.mpr (hx' i)
  exact ((c.plus.fst i).comp (k.comp (c.plus.inl _))).add
    ((c.plus.snd i).comp ((c.z.d0 i).comp (c.plus.inr _)))

lemma second_q (i : ℤ) :
    BoundTo J ((G.run.second x S.sum N.sum hx g).q i) (c.mid i) (c.exit i) := by
  obtain ⟨i, rfl⟩ : ∃ j, j + 1 = i := ⟨_, sub_add_cancel ..⟩
  rw [Flight.second_q]
  exact (c.drop _).sub ((c.h i).comp ((c.stable_d hx' i).comp (c.drop _)))

lemma second_j (i : ℤ) :
    BoundTo J ((G.run.second x S.sum N.sum hx g).j i) (c.exit i) (c.mid i) := by
  rw [Flight.second_j]
  exact (c.embed i).sub ((c.embed i).comp ((c.stable_d hx' i).comp (c.h i)))

lemma stable : Stable (mapUp J ((G.run.red x).d N.sum)) c.exit := by
  intro i
  have a := c.stable_d hx' i
  have b := a.sub (a.comp ((c.h i).comp a))
  rw [mapUp, G.run.red_d x S.sum]
  exact ((c.embed i).comp (b.comp (c.drop _))).factors

lemma restricts :
    ((G.run.move x X.sum S.sum N.sum hx g).map J).Restricts c.start c.exit where
  hom i := ((c.first_j x hx i).comp (c.second_q hx g hx' i)).factors
  inv i := ((c.second_j hx g hx' i).comp (c.first_q x hx i)).factors
  left i := ((c.first_j x hx _).comp ((c.h i).comp (c.first_q x hx i))).factors
  right i :=
    ((c.second_j hx g hx' _).comp ((c.first_h x hx i).comp (c.second_q hx g hx' i))).factors

end Cargo

lemma inr_mapAt (i : ℤ) :
    (G.base.seat i).inr ≫ G.run.mapAt X.sum N.sum i = (G.core.seat i).inl := by
  rw [Layers.seat_inr, Layers.seat_inl, Slots.dia, Flight.mapAt, BinSum.map_map, Slots.dia]
  congr 1
  · change _ ≫ _ ≫ (G.run.both _).snd = _
    apply (G.core.lane _).hom_ext <;>
      simp [Flight.both, SumFrame.assoc_snd, run]
  · change _ ≫ _ ≫ ((G.run.both _).snd - (G.run.both _).fst ≫ _) = _
    apply (G.core.lane _).hom_ext <;>
      simp [Flight.both, SumFrame.assoc_snd, SumFrame.assoc_fst, run]

lemma inr_hom_zero (b : G.run.AtStart) (x : Blocks X.lane)
    (hx : IsDiff x) (g : G.run.Fits x) :
    (G.base.seat 0).inr ≫ (G.run.move x X.sum S.sum N.sum hx g).hom 0 =
      (G.core.seat 0).inl := by
  rw [show (0 : ℤ) = -1+1 from rfl, b.hom_zero _ _ _ _ _ _ _ (by decide), G.inr_mapAt]

end Hangar

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
