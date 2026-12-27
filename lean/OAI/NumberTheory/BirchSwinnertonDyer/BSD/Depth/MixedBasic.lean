module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Debt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.Rescale


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

namespace BSD.Depth

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [CostCat C]
variable {I J : Type*} {X Y Z : I → DSeq C}

structure MixedWt (u : I → ℝ) (l : I → Label) (w : I → ℝ) (F : ∀ i, Mat (X i) (Y i)) :
    Prop where
  source : Format u (fun i => (X i).toShape)
  target : Format u (fun i => (Y i).toShape)
  regular : Regular u l
  entries : Debt (Entry.param u) (fun e => e.dx) (fun e => e.dy)
    (fun e : MEntry X Y => w e.i + (l e.i).phi e.dx e.dy)
    (fun e => F e.i e.y e.x)

abbrev MixedBound {X Y : DSeq C} (l : Label) (F : Mat X Y) :=
  MixedWt (fun _ : Unit => 0) (fun _ => l) (fun _ => 0) (fun _ => F)

variable {u u' w w' : I → ℝ} {l m : I → Label} {F G : ∀ i, Mat (X i) (Y i)}

namespace MixedWt

abbrev ball (s : Shape) (P : Growth) (i : s.ι) : ℝ := -P (s.d i : ℝ)⁻

section

variable [Linear ℝ C] [CostLinear ℝ C]

abbrev change {S T : DSeq C} (Q P : Growth) (F : Mat S T) : Mat S T :=
  F.rescale ℝ (ball S.toShape Q) (ball T.toShape P)

theorem iff :
    MixedWt u l w F ↔ ∀ P : Growth, ∃ Q, PWt u l w (fun i => change Q P (F i)) := by
  constructor
  · intro h P
    obtain ⟨Q,hQ⟩ := (debt_iff ℝ).mp h.entries P
    exact ⟨Q,h.source,h.target,h.regular,hQ⟩
  · intro h
    obtain ⟨_,h0⟩ := h 0
    refine ⟨h0.source,h0.target,h0.regular,(debt_iff ℝ).mpr (fun P => ?_)⟩
    obtain ⟨Q,hQ⟩ := h P
    exact ⟨Q,hQ.entries⟩

lemma bound (hf : MixedWt u l w F) (i : I) : MixedBound (l i) (F i) := by
  refine iff.mpr fun P => ?_
  obtain ⟨Q,hQ⟩ := iff.mp hf P
  exact ⟨Q,hQ.pbound i⟩

lemma mono (hf : MixedWt u l w F) (hu : Poly u' u) : MixedWt u' l w F := by
  refine iff.mpr fun P => ?_
  obtain ⟨Q,hQ⟩ := iff.mp hf P
  exact ⟨Q,hQ.mono hu⟩


lemma reindex (hf : MixedWt u l w F) (e : J → I) :
    MixedWt (fun j => u (e j)) (fun j => l (e j)) (fun j => w (e j)) (fun j => F (e j)) := by
  refine iff.mpr fun P => ?_
  obtain ⟨Q,hQ⟩ := iff.mp hf P
  exact ⟨Q,hQ.preindex e⟩

lemma of_le_add (hf : MixedWt u l w F) {p} (hp : Poly u p) (hw : ∀ i, w i ≤ w' i + p i) :
    MixedWt u l w' F := by
  refine iff.mpr fun P => ?_
  obtain ⟨Q,hQ⟩ := iff.mp hf P
  exact ⟨Q,hQ.of_le_add hp hw⟩

lemma weaken (hf : MixedWt u l w F) (hm : Regular u m) (hl : ∀ i, l i ≤ m i) :
    MixedWt u m w F := by
  refine iff.mpr fun P => ?_
  obtain ⟨Q,hQ⟩ := iff.mp hf P
  exact ⟨Q,hQ.weaken hm hl⟩

lemma id (hX : Format u (fun i => (X i).toShape)) :
    MixedWt u (fun _ => Label.basic) (fun _ => 0) (fun i => Mat.id (X i)) := by
  refine iff.mpr fun P => ⟨P,?_⟩
  simp only [change, Mat.rescale_id]
  exact DWt.id hX
end

lemma add (hf : MixedWt u l w F) (hg : MixedWt u l w G) :
    MixedWt u l w (fun i => F i + G i) :=
  ⟨hf.source,hf.target,hf.regular,fun P => (hf.entries P).add (hg.entries P)⟩

lemma neg (hf : MixedWt u l w F) :
    MixedWt u l w (fun i => -F i) :=
  ⟨hf.source,hf.target,hf.regular,fun P => (hf.entries P).neg⟩

lemma zero (hX : Format u (fun i => (X i).toShape)) (hY : Format u (fun i => (Y i).toShape))
    (hl : Regular u l) :
    MixedWt u l w (fun i => (0 : Mat (X i) (Y i))) :=
  ⟨hX,hY,hl,fun _ => ScaledWeight.zero⟩

end MixedWt

variable [Linear ℝ C] [CostLinear ℝ C]

namespace MixedBound

variable {S T U V : DSeq C} {A : Mat S T} {B : Mat T U} {D : Mat U V} {a b c : Label}

lemma pair (hf : MixedBound a A) (hg : MixedBound b B) : A.Pair B := by
  obtain ⟨P,hP⟩ := MixedWt.iff.mp hg 0
  obtain ⟨Q,hQ⟩ := MixedWt.iff.mp hf P
  exact (Mat.pair_rescale ..).mp (DBound.pair hQ hP)

lemma triple (hf : MixedBound a A) (hg : MixedBound b B) (hh : MixedBound c D) :
    A.Triple B D := by
  obtain ⟨R,hR⟩ := MixedWt.iff.mp hh 0
  obtain ⟨P,hP⟩ := MixedWt.iff.mp hg R
  obtain ⟨Q,hQ⟩ := MixedWt.iff.mp hf P
  exact (Mat.triple_rescale ..).mp (DBound.triple hQ hP hR)

lemma id : MixedBound Label.basic (Mat.id S) :=
  MixedWt.id (.const ..)

omit [Linear ℝ C] [CostLinear ℝ C] in
lemma zero : MixedBound a (0 : Mat S T) :=
  MixedWt.zero (.const ..) (.const ..) (.const ..)

lemma weaken (hf : MixedBound a A) (h : a ≤ b) : MixedBound b A :=
  MixedWt.weaken hf (.const ..) (fun _ => h)

lemma add_sup {A' : Mat S T} (hf : MixedBound a A) (hg : MixedBound b A') :
    MixedBound (a ⊔ b) (A + A') :=
  MixedWt.add (hf.weaken le_sup_left) (hg.weaken le_sup_right)

end MixedBound

namespace MixedWt

lemma comp {H : ∀ i, Mat (Y i) (Z i)} (hf : MixedWt u l w F) (hg : MixedWt u m w' H) :
    MixedWt u (fun i => l i * m i) (fun i => w i + w' i) (fun i => (F i).comp (H i)) := by
  refine iff.mpr fun P => ?_
  obtain ⟨R,hR⟩ := iff.mp hg P
  obtain ⟨Q,hQ⟩ := iff.mp hf R
  refine ⟨Q,?_⟩
  have e (i : I) : change Q P ((F i).comp (H i)) =
      (change Q R (F i)).comp (change R P (H i)) :=
    ((hf.bound i).pair (hg.bound i)).rescale_comp ..
  simp only [e]
  exact hQ.comp hR

end MixedWt

lemma MixedBound.comp {S T U : DSeq C} {A : Mat S T} {B : Mat T U} {a b : Label}
    (hf : MixedBound a A) (hg : MixedBound b B) : MixedBound (a * b) (A.comp B) := by
  simpa using MixedWt.comp hf hg


variable (C)

abbrev mixedSys : MatSystem C (DSeq C) where
  seq S := S
  good A := ∃ a, MixedBound a A

instance : (mixedSys C).Law where
  isTop := inferInstance
  id _ := ⟨_, MixedBound.id⟩
  zero _ _ := ⟨Label.basic,MixedBound.zero⟩
  add := fun ⟨_,h⟩ ⟨_,g⟩ => ⟨_,h.add_sup g⟩
  neg := fun ⟨_,h⟩ => ⟨_,MixedWt.neg h⟩
  pair := fun ⟨_,h⟩ ⟨_,g⟩ => h.pair g
  triple := fun ⟨_,h⟩ ⟨_,g⟩ ⟨_,k⟩ => h.triple g k
  comp := fun ⟨_,h⟩ ⟨_,g⟩ => ⟨_,h.comp g⟩

abbrev MixedCat := (mixedSys C).Cat

variable {C}

abbrev DSeq.mixed (S : DSeq C) : MixedCat C := ⟨S⟩

omit [Linear ℝ C] [CostLinear ℝ C] in
lemma MatSystem.Hom.mixedBound {S T : MixedCat C} (f : S ⟶ T) :
    ∃ a, MixedBound a f.mat :=
  f.good


section
omit [Linear ℝ C] [CostLinear ℝ C]
lemma MixedWt.pwt (hf : MixedWt u l w F)
    (hx : Poly (Entry.param u) (fun e : MEntry X Y => (e.dx : ℝ)⁻)) :
    PWt u l w F :=
  ⟨hf.source,hf.target,hf.regular,of_weight
    (hf.entries.weight.mono ((Poly.refl _).abs.add hx.abs))⟩

lemma DWt.mixed (hf : PWt u l w F)
    (hy : Poly (Entry.param u) (fun e : MEntry X Y => (e.dy : ℝ)⁻)) :
    MixedWt u l w F := by
  refine ⟨hf.source,hf.target,hf.regular, ?_⟩
  have hu : Poly (fun e : MEntry X Y => |Entry.param u e| + |(e.dx : ℝ)⁻|) (Entry.param u) :=
    (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (abs_nonneg _)
  exact Debt.of_weight (hy.mono hu) (hf.entries.weight.mono hu)

lemma MixedWt.toPWt (hf : MixedWt u l w F) (hx : ∀ i, (X i).toShape.Nonneg) :
    PWt u l w F :=
  hf.pwt ((Poly.const _ 0).congr fun _ =>
    (negPart_eq_zero.mpr (Int.cast_nonneg (hx _ _))).symm)

lemma DWt.toMixed (hf : PWt u l w F) (hy : ∀ i, (Y i).toShape.Nonneg) :
    MixedWt u l w F :=
  hf.mixed ((Poly.const _ 0).congr fun _ =>
    (negPart_eq_zero.mpr (Int.cast_nonneg (hy _ _))).symm)


variable {S T : DSeq C} {a : Label} {A : Mat S T}

lemma MixedBound.toPBound (hf : MixedBound a A) (hx : S.toShape.Nonneg) :
    PBound a A :=
  MixedWt.toPWt hf (fun _ => hx)

lemma DBound.toMixedBound (hf : PBound a A) (hy : T.toShape.Nonneg) :
    MixedBound a A :=
  DWt.toMixed hf (fun _ => hy)

/-- With nonnegative source. -/
abbrev mixedProp (f : S.mixed ⟶ T.mixed) (hx : S.toShape.Nonneg) :
    S.prop ⟶ T.prop := ⟨f.mat, let ⟨a,h⟩ := f.mixedBound; ⟨a,(),h.toPBound hx⟩⟩

/-- With nonnegative target. -/
abbrev propMixed (f : S.prop ⟶ T.prop) (hy : T.toShape.Nonneg) :
    S.mixed ⟶ T.mixed := ⟨f.mat, let ⟨a,h⟩ := f.pbound; ⟨a,h.toMixedBound hy⟩⟩

end
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
