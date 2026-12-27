module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Aurora

/-!
# The reduced archimedean pair

After reduction the depth spaces are just singletons (Dots).
We can read off an ordinary pair, i.e. with no propagation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph

open _root_.CategoryTheory CategoryTheory Limits P3 Vol Paired Depth Rec Fold Compare

variable {P : Probe.{0}} [P.Saturated]

/-- Full subcategory on Dots. -/
structure Pinpoint (P : Probe.{0}) [P.Saturated] where
  point : Ban ℝ P

namespace Pinpoint

abbrev pt (x : Pinpoint P) := dot x.point

instance : Category (Pinpoint P) where
  Hom x y := pt x ⟶ pt y
  id x := 𝟙 (pt x)
  comp f g := CategoryStruct.comp (obj := PropCat (Ban ℝ P)) f g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

instance : Preadditive (Pinpoint P) where
  homGroup x y := inferInstanceAs (AddCommGroup (pt x ⟶ pt y))
  add_comp x y z := Preadditive.add_comp (pt x) (pt y) (pt z)
  comp_add x y z := Preadditive.comp_add (pt x) (pt y) (pt z)

variable (P)

abbrev forget : Pinpoint P ⥤ PropCat (Ban ℝ P) where
  obj := pt
  map f := f

instance : (forget P).Additive where
  map_add := rfl

abbrev place : Seed P ⥤ Pinpoint P where
  obj x := ⟨x.out.arch⟩
  map {x} _ f := shine (Seed.day x) ((Seed.plant P).map f)
  map_id _ := shine_id _
  map_comp _ _ := shine_comp _ _ _ _

instance : (place P).Additive where
  map_add := rfl

abbrev read : Pinpoint P ⥤ Ban ℝ P where
  obj := point
  map f := Dot.val f
  map_id _ := Dot.id _
  map_comp _ _ := Dot.comp ..

instance : (read P).Additive where
  map_add := rfl

end Pinpoint

namespace Reduction

variable {R : Slots (Seed P)} {a : Pre (Seed.raised R)}
  {sl : Sleeve R} (k : Reduction a sl) (l : a.Dawn)

abbrev pin := k.N.image (Pinpoint.place P)

abbrev pins : Blocks k.pin.lane where
  a := (k.lit l).a
  b := (k.lit l).b
  c := (k.lit l).c
  p := (k.lit l).p

lemma pin_d (i) :
    (Pinpoint.forget P).map ((k.pins l).d k.pin.sum i) = k.litD l i :=
  Blocks.map_d ..

abbrev cut := k.N.image (Seed.forget P)
abbrev sand := k.cut.image (Lat.archFunctor P)
abbrev line : Blocks k.sand.lane := (k.pins l).map (Pinpoint.read P)

lemma twin_entry :
    Twin.Entry (k.line l) ((k.lit l).map (PropCat.complexify P)) := by
  rintro (_|_|_|_) _ <;> rfl

lemma line_d (i) :
    (k.line l).d k.sand.sum i = Dot.val (k.litD l i) := by
  rw [← pin_d]
  exact (Blocks.map_d (Pinpoint.read P) _ k.pin.sum i).symm

lemma line_ne (i) (hi : i ≠ 0) :
    (k.line l).d k.sand.sum i = (Lat.archFunctor P).map (k.net.blocks.d k.cut.sum i) := by
  rw [line_d, lit_unchanged k l i hi, ← Seed.plant_root_d, Seed.arch, Blocks.map_d]
  rfl

end Reduction

namespace Reduction

variable {R : Slots (Seed P)} {a : Pre (Seed.raised R)}
  {sl : Sleeve R} (k : Reduction a sl) (l : a.Dawn)

/-- Once the assignment of degree-zero columns agrees with
augmentation, the Telex is tuned to our reduced pair. -/
structure Meridian (t : Telex (Lat.archFunctor P)) : Prop where
  x : t.x = k.net
  line : HEq t.loud (k.line l)

variable {k l} {t : Telex (Lat.archFunctor P)}

lemma Meridian.measure {s : Speed} (h : k.Meridian l t)
    (d : k.economy.Temper s) (ha : t.tune.Returned) :
    Measure s (l.x.map (PropCat.complexify P)) (2 * t.tune.shift) := by
  obtain ⟨x, slim, loud, coda, loud_ok, coda_ok, steps⟩ := t
  obtain ⟨hx,he⟩ := h
  change x = _ at hx
  subst x
  have e : loud = k.line l := eq_of_heq he
  subst loud
  exact k.lit_measure l d (Telex.measure _ ha (k.twin_entry l))

end Reduction

namespace Reduction

variable {R : Slots (Seed P)} {a : Pre (Seed.raised R)}
  {sl : Sleeve R} (k : Reduction a sl) (l : a.Dawn)
  {ι : Type} [Fintype ι] {J U W : Seed P}
  (f : Fixture ι W U)
  (seat : J ≅ k.N.term 0)
  (note : U ⟶ k.N.term 1)
  (clef : U.out.arch ≅ J.out.arch)

abbrev leaf (P : Probe.{0}) [P.Saturated] :=
  Seed.forget P ⋙ Lat.archFunctor P

/-- Checking the line read out by a Telex, on local marking columns.
`foot` and `marks` are before reduction; seat is the reduced foot (with
a choice of inverse); note is assembled from the reduced marks
on the given basis `f`. At infinity we choose local columns for J
matching the frame `clef`, and we know that those columns carry the
marks in the augmented differential before reduction.
Then in lane zero we get exactly
the differential obtained by marking after reduction on this frame.
-/
lemma line_zero
    (foot : J.under ⟶ a.X.term 0)
    (marks : ι → (W.under ⟶ a.X.term 1))
    (seated : (Seed.plant P).map seat.hom = foot ≫ k.move.hom 0)
    (noted : ∀ i, (Seed.plant P).map (f.col i ≫ note) =
      marks i ≫ k.move.hom 1)
    (col : ι → (sun W.under ⟶ sun J.under))
    (played : ∀ i, (leaf P).map (f.col i) ≫ clef.hom = Dot.val (col i))
    (aug : ∀ i, col i ≫ shine (Seed.day _) foot ≫ l.d 0 =
      shine (Seed.day _) (marks i)) :
    (k.line l).d k.sand.sum 0 =
      (leaf P).map seat.inv ≫ clef.inv ≫ (leaf P).map note := by
  erw [k.line_d, ← cancel_epi ((leaf P).map seat.hom), ← Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id, (leaf P).map_id, Category.id_comp,
    ← cancel_epi clef.hom, Iso.hom_inv_id_assoc]
  refine (f.image (leaf P)).col_ext (fun i => ?_)
  erw [Fixture.image_col, ← Category.assoc, played, ← Functor.map_comp]
  have key : col i ≫ shine (Seed.day _) ((Seed.plant P).map seat.hom) ≫ k.litD l 0 =
      shine (Seed.day _) ((Seed.plant P).map (f.col i ≫ note)) := by
    erw [seated, noted, shine_comp _ (l.sky.term _), Category.assoc,
      k.lit_first l, reassoc_of% aug, ← shine_comp]
  have e := congrArg (Dot.val (x := W.out.arch) (y := (k.N.term 1).out.arch)) key
  erw [Dot.comp (y := J.out.arch), Dot.comp (y := (k.N.term 0).out.arch)] at e
  exact e

end Reduction
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph
