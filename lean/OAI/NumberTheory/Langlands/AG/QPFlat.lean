module

public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

/-!
# Flat and smooth maps to ordinary spaces
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Flat/smooth properties over quasi-projective spaces. -/
class QPFlatAPI : Prop where
  flat {X Y : Space k} [QP Y] (f : X ⟶ Y) (d : ℕ) :
    BFlat f d ↔ QP X ∧ Flat f ∧ FibersPureDim f d
  smooth {X Y : Space k} [QP Y] (f : X ⟶ Y) (d : ℕ) :
    BSmooth f d ↔ QP X ∧ Smooth f ∧ FibersPureDim f d
  etale {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} : Etale f → BSmooth f 0
  flat_pt (X : Space k) (d : ℕ) : BFlat (toPt X) d ↔ QP X ∧ PureDim X d
  smooth_pt (X : Space k) (d : ℕ) :
    BSmooth (toPt X) d ↔ QP X ∧ Smooth (toPt X) ∧ PureDim X d

variable {k} [QPFlatAPI k] {X Y : Space k} [QP Y] {f : X ⟶ Y} {d : ℕ}

lemma BFlat.qp (h : BFlat f d) : QP X :=
  ((QPFlatAPI.flat _ _).mp h).1

lemma BFlat.flat (h : BFlat f d) : Flat f :=
  ((QPFlatAPI.flat _ _).mp h).2.1

lemma BFlat.fibers (h : BFlat f d) : FibersPureDim f d :=
  ((QPFlatAPI.flat _ _).mp h).2.2

lemma BSmooth.qp (h : BSmooth f d) : QP X :=
  ((QPFlatAPI.smooth _ _).mp h).1

lemma BSmooth.smooth (h : BSmooth f d) : Smooth f :=
  ((QPFlatAPI.smooth _ _).mp h).2.1

lemma BSmooth.fibers (h : BSmooth f d) : FibersPureDim f d :=
  ((QPFlatAPI.smooth _ _).mp h).2.2

lemma BFlat.pureDim (h : BFlat (toPt X) d) : PureDim X d :=
  ((QPFlatAPI.flat_pt _ _).mp h).2

variable [QP X]

lemma Flat.bflat (h : Flat f) (hd : FibersPureDim f d) : BFlat f d :=
  (QPFlatAPI.flat _ _).mpr ⟨inferInstance,h,hd⟩

lemma Smooth.bsmooth (h : Smooth f) (hd : FibersPureDim f d) : BSmooth f d :=
  (QPFlatAPI.smooth _ _).mpr ⟨inferInstance,h,hd⟩

lemma Etale.bsmooth (h : Etale f) : BSmooth f 0 := QPFlatAPI.etale h

lemma PureDim.bflat (h : PureDim X d) : BFlat (toPt X) d :=
  (QPFlatAPI.flat_pt _ _).mpr ⟨inferInstance,h⟩

lemma Smooth.bsmooth_pt (h : Smooth (toPt X)) (hd : PureDim X d) :
    BSmooth (toPt X) d :=
  (QPFlatAPI.smooth_pt _ _).mpr ⟨inferInstance,h,hd⟩

end OAI.NumberTheory.Langlands.AG
