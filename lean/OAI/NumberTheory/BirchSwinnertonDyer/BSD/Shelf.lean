module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Reach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Literal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Defs

/-! # Books of literal columns

Sufficient criterion for richness on a stream or a tail. And prefix lifts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol BSD.Bound
namespace BSD.Depth
open DSeq Read

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

lemma DSeq.Tame.colWt {I : Type} {u : I → ℝ} {A : I → C} {X : I → DSeq C}
    {f : ∀ i, core (A i) ⟶ X i} (h : DSeq.Tame (tameSys C) u f) :
    ColWt (weightSys C) u (fun i x => f i x ()) := by
  unfold ColWt
  refine (h.entries.reindex (fun p : Σ i, (X i).ι => ⟨p.1,(),p.2⟩)).mono ?_
  simp only [Entry.param,Entry.dx,Entry.dy]
  change Poly _ (fun p : Σ i, (X i).ι => |u p.1| + ell (0:ℤ) + _)
  simp only [Int.cast_zero,ell_zero,add_zero]
  exact .refl _

structure Shelf (X : DSeq C) where
  Sec : Type
  dom : Sec → C
  col (s : Sec) : core (dom s) ⟶ X
  ht : Sec → ℝ

namespace Shelf
variable {X : DSeq C}

abbrev book (s : Shelf X) : Book X :=
  ⟨_,s.dom,fun a j => s.col a j (),s.ht⟩

abbrev tail (s : Shelf X) (k : ℤ) : Shelf (X.tail k) :=
  ⟨_,s.dom,fun a => s.col a ≫ X.proj (X.ge k),s.ht⟩

abbrev select (s : Shelf X) (P : s.Sec → Prop) : Shelf X :=
  ⟨Subtype P, fun a => s.dom a.1, fun a => s.col a.1, fun a => s.ht a.1⟩

omit [CostCat C] in
lemma book_lower (s : Shelf X) (a : s.Sec) :
    ∃ m, Through m (s.book.col a) 0 := by
  obtain ⟨m,h⟩ := (s.col a).literal.fwd 0
  exact ⟨m,fun _ e => h.eq_zero le_rfl e⟩

variable {I : Type} {X : I → DSeq C}

/-- Literal column bounds. -/
structure Control (u : I → ℝ) (s : ∀ i, Shelf (X i)) : Prop where
  obj : RTame (tameSys C) u X
  col {J : Type} {w : J → ℝ} (r : J → I) (hr : Poly w (fun j => u (r j)))
    (a : ∀ j, (s (r j)).Sec) (ma : Poly w fun j => (s (r j)).ht (a j)) :
    DSeq.Tame (tameSys C) w (fun j => (s (r j)).col (a j))

/-- Arbitrary ball lifts (required only for inputs in the given
substream), with the column chosen satisfying P. -/
def Fills (u : I → ℝ) (s : ∀ i, Shelf (X i))
    (p : ∀ i, (X i).ι → Prop) (P : ∀ i, (s i).Sec → Prop) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    ∀ n : J → ℕ, (Moderate w fun j => n j) →
    ∃ (a : ∀ j, (s (r j)).Sec)
      (g : ∀ j, X (r j) ⟶ core ((s (r j)).dom (a j))),
      (Poly w fun j => (s (r j)).ht (a j)) ∧ (∀ j, P (r j) (a j)) ∧
      DSeq.Tame (tameSys C) w g ∧
      ∀ j (x : (X (r j)).Ball (n j)) (_hx : p (r j) x) y
        (_hy : (X (r j)).d y < n j + 1),
        (g j ≫ (s (r j)).col (a j)) y x = Mat.id _ y x

variable {u : I → ℝ} {s : ∀ i, Shelf (X i)} {P : ∀ i, (s i).Sec → Prop}
    {p : ∀ i, (X i).ι → Prop} {k : I → ℤ}

lemma Control.select (h : Control u s) :
    Control u (fun i => (s i).select (P i)) :=
  ⟨h.obj, fun r hr a => h.col r hr (fun j => (a j).1)⟩

lemma Control.tail (h : Control u s) : Control u (fun i => (s i).tail (k i)) :=
  ⟨h.obj.restr _, fun r hr a ma => (h.col r hr a ma).comp (.proj (h.obj.test r hr) _)⟩

lemma Fills.select (h : Fills u s p P) :
    Fills u (fun i => (s i).select (P i)) p (fun _ _ => True) := by
  intro J w r hr n mn
  obtain ⟨a,g,ma,pa,t,hg⟩ := h r hr n mn
  exact ⟨fun j => ⟨a j,pa j⟩, g, ma, fun _ => trivial, t, hg⟩

lemma Fills.tail (h : Fills u s (fun i => (X i).ge (k i)) P) :
    Fills u (fun i => (s i).tail (k i)) (fun _ _ => True) P := by
  intro J w r hr n mn
  obtain ⟨a,g,ma,pa,t,hg⟩ := h r hr n mn
  refine ⟨a,_,ma,pa,(DSeq.Tame.incl t.source _).comp t, ?_⟩
  rintro j ⟨x,hx⟩ _ y hy
  simp only [Shelf.tail]
  rw [Category.assoc,incl_comp_apply,← Category.assoc,comp_proj_apply,
      hg j ⟨x.1,hx⟩ x.2 _ hy]
  by_cases e : y = x
  · subst y; simp
  · rw [Mat.id_ne (fun f => e (Subtype.ext f)), Mat.id_ne e]

lemma Control.rich (h : Control u s) (fill : Fills u s (fun _ _ => True) P) :
    Rich (weightSys C) u (fun i => (s i).book) where
  format := h.obj.format
  lower i := (s i).book_lower
  col r hr a ma := (h.col r hr a ma).colWt
  lift r hr n mn := by
    obtain ⟨a,g,ma,-,t,hg⟩ := fill r hr n mn
    refine ⟨a,fun j x => g j () x,ma,?_,?_⟩
    · refine (t.reindex Sigma.fst).get (fun _ => ())
        (fun p : Σ j, (X (r j)).Ball (n j) => p.2.val) (.const _ (0:ℤ)) ?_
      exact (mn.comp Sigma.fst).of_le' fun p => by norm_cast; simpa using (Int.ofNat_le.mpr p.2.property)
    · rintro j x y hy
      refine (comp_core_apply (g j) ((s _).col _) y x).symm.trans
        ((hg j x trivial y hy).trans ?_)
      by_cases e : y = x
      · subst y; simp
      · simp [e]

lemma Control.pacts (h : Control u s) (i : I) (a) : PActs ((s i).col a) := by
  obtain ⟨m,b⟩ := ((s i).col a).literal.fwd 0
  apply (h.col (fun _ => i) (.const 0 _) (fun _ => a) (.const ..)).pacts () (d := -(m:ℝ))
  intro y x e
  simpa using b e le_rfl

end Shelf
end BSD.Depth

namespace BSD.P4.XTide

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

open Depth DSeq

/-- Prefix [k,l) with room at the base chamber. -/
structure Jetty (v : V) (k l : ℤ) where
  base : Pole V
  pole : Pole V
  bump : Bump v base pole
  start : (k:ℝ) = -pole v
  stop : (max (k:ℝ) l) = -base v

namespace Jetty
variable {k l : ℤ} {w : V}

/-- Supported on v,w, with degree at least m. -/
def wide (hw : w ≠ v) (k l : ℤ) (m : ℝ) : Jetty v k l :=
  let a := raiseTo m (anchor 0 v (max (k:ℝ) l)) w
  have stop : (max (k:ℝ) l) = -a v :=
    (anchor.depth ..).trans (congrArg Neg.neg ((raiseTo_bump ..).away hw.symm))
  ⟨a,anchor a v k,Bump.update (le_neg.mpr ((le_max_left ..).trans stop.le)),
    anchor.depth ..,stop⟩

lemma wide_deg (hw : w ≠ v) (k l : ℤ) (m : ℝ) : m ≤ deg (wide hw k l m).base :=
  raiseTo_deg ..

lemma support (hw : w ≠ v) (k l : ℤ) (m : ℝ) (x : V) (hv : x ≠ v) (hn : x ≠ w) :
    (wide hw k l m).pole x = 0 := by
  rw [← (wide hw k l m).bump.away hv]
  exact ((raiseTo_bump ..).away hn).symm.trans (anchor.away hv)

section
variable (j : Jetty v k l) {X : Wide V C} (F : X.Frame)
  (hi : X.High j.base)

lemma high (hi : X.High j.base) : X.High j.pole := hi.mono j.bump.le

def band (hi : X.High j.base) : SplitEpi (X.read v l (j.high hi) j.start.le) :=
  F.lift hi j.bump j.start ((le_max_right ..).trans j.stop.le)

variable [∀ A B : C, TopologicalSpace (A ⟶ B)] [IsTopCat C]
  {Y : Band C} (b : Y.Coords) (f : (X.band v).B k l ⟶ Y.B k l) [IsIso f]

/-- Lift from any stream with such band coordinates. -/
def launch (hi : X.High j.base) : Y.LA ⟶ core (X.E j.pole) :=
  b.proj k l ≫ coreMap (inv f ≫ (j.band F hi).section_)

lemma launch_proj (g : core (X.E j.pole) ⟶ Y.LA)
    (hg : g ≫ b.proj k l = coreMap (X.read v l (j.high hi) j.start.le ≫ f)) :
    j.launch F b f hi ≫ g ≫ b.proj k l = b.proj k l := by
  rw [hg,launch,Category.assoc,coreMap_comp,Category.assoc,(j.band F hi).id_assoc]
  simp

lemma launch_head (g : core (X.E j.pole) ⟶ Y.LA) (d : g.Allows 0 k)
    (hg : g ≫ b.proj k l = coreMap (X.read v l (j.high hi) j.start.le ≫ f)) :
    j.launch F b f hi ≫ g ≫ Y.LA.mask (Y.LA.lt l) = Y.LA.mask (Y.LA.mid k l) := by
  have : g ≫ Y.LA.mask (Y.LA.ge k) = g := by rwa [← col_allows_iff]
  rw [← this,Category.assoc g,mask_comp]
  change _ ≫ g ≫ Y.LA.mask (Y.LA.mid k l) = _
  rw [← b.proj_incl]
  simpa only [Category.assoc] using (j.launch_proj F hi b f g hg) =≫ b.incl k l

lemma launch_ball (g : core (X.E j.pole) ⟶ Y.LA) (d : g.Allows 0 k)
    (hg : g ≫ b.proj k l = coreMap (X.read v l (j.high hi) j.start.le ≫ f))
    (x : Y.LA.ι) (hx : Y.LA.mid k l x) (y : Y.LA.ι) (hy : Y.LA.lt l y) :
    (j.launch F b f hi ≫ g) y x = Mat.id _ y x := by
  rw [← comp_mask_apply _ _ _ _ hy, Category.assoc,
      j.launch_head F hi b f _ d hg, mask_apply _ _ _ hx]

end

section
variable {I : Type} {k l : I → ℤ} {h : V → ℝ} {u : I → ℝ}

structure Price (h : V → ℝ) (u : I → ℝ)
    (j : ∀ i, Jetty v (k i) (l i)) : Prop where
  left : Moderate u fun i => k i
  right : Moderate u fun i => l i
  base : SmallPole h u fun i => (j i).base
  pole : SmallPole h u fun i => (j i).pole

lemma price (hw : w ≠ v) (mk : Moderate u fun i => k i) (ml : Moderate u fun i => l i)
    {m} (mm : Moderate u m) : Price h u fun i => wide hw (k i) (l i) (m i) :=
  let a := ((SmallPole.zero h u).anchor (v := fun _ => v) (.const ..) (mk.max ml)).raiseTo
    (v := fun _ => w) mm (.const ..)
  ⟨mk,ml,a,a.anchor (.const ..) mk⟩

variable [∀ A B : C, TopologicalSpace (A ⟶ B)] [IsTopCat C]
    {j : ∀ i, Jetty v (k i) (l i)}
    {T : TameSys C} [T.Law] {X : I → Wide V C} {F : ∀ i, (X i).Frame}
    {Y : I → Band C} {b : ∀ i, (Y i).Coords}
    {f : ∀ i, ((X i).band v).B (k i) (l i) ⟶ (Y i).B (k i) (l i)} [∀ i, IsIso (f i)]

lemma Price.launch (p : Price h u j) (mF : Wide.Frame.Tame T h u F)
    (mb : Band.Coords.Tame T u b) (cheap : T.GoodMap u fun i => inv (f i))
    (hi : ∀ i, (X i).High (j i).base) :
    DSeq.Tame T u fun i => (j i).launch (F i) (b i) (f i) (hi i) :=
  let mp := mb.proj p.left p.right
  mp.comp (.coreMap mp.target.of_core
    (mF.obj.here.E p.pole fun i => (j i).high (hi i))
    (cheap.comp (mF.lift (.const ..) p.base p.pole p.right hi (fun i => (j i).bump)
      (fun i => (j i).start) _)))

end
end Jetty
end BSD.P4.XTide

end OAI.NumberTheory.BirchSwinnertonDyer
