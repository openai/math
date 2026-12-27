module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Align
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Wide.Band

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

-- Uniform assumptions in a family of results (even for simple helpers).

/-- Tameness of a chosen literal splitting. -/
structure _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Splitting.HasLiteral
    (T : TameSys C) {I : Type} (u : I → ℝ)
    {X Y Z : I → DSeq C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (e : ∀ i, Splitting (f i) (g i)) : Prop where
  r : DSeq.Tame T u (fun i => (e i).r)
  s : DSeq.Tame T u (fun i => (e i).s)

/-! ## Laurent splitting

Use frames aligned at every concatenation. In the resulting dyadic
coordinates the Laurent maps are diagonal. Transport the splitting
back by coordinate change. For tameness of the transported splitting, see
`StraightSES.laurent_tame` and its split-epi counterpart
`StraightEpic.laurent_tame`.
-/

section Point
open Splitting _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Tree
variable {X Y Z : Band C}

structure StraightEpic (g : Y ⟶ Z) where
  straight : g.Fits 1
  split (k l : ℝ) : SplitEpi (straight.same k l)

structure StraightSES (f : X ⟶ Y) (g : Y ⟶ Z) where
  first : f.Fits 1
  second : g.Fits 1
  split (k l : ℝ) : Splitting (first.same k l) (second.same k l)

variable {f : X ⟶ Y} {g : Y ⟶ Z}

abbrev StraightSES.epic (e : StraightSES f g) : StraightEpic g where
  straight := e.second
  split k l := (e.split k l).right

namespace StraightEpic
variable (e : StraightEpic g) (G : Y.Frame) (H : Z.Frame)
  (d : Y.Coords) (p : Z.Coords)

def frame : Y.Frame where
  split a b := align₂ (G.split a b) (H.split a b) (e.split _ _) (e.straight.tr_same a le_rfl)

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma follows [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {Y Z : Band C} {g : Y ⟶ Z} (e : StraightEpic g) (G : Y.Frame) (H : Z.Frame) :
    e.straight.Follows (e.frame G H) H :=
  fun a b => aligned₂ _ _ _ (e.straight.tr_same a le_rfl) (e.straight.tr_same le_rfl b)

abbrev unit (i : ℤ) : SplitEpi (e.straight.unit i) := e.split _ _

def dyadic : SplitEpi (g.laurent (coordinates (e.frame G H)) (coordinates H)) where
  section_ := diag fun i => (e.unit i).section_
  id := by simp [Hom.Fits.Follows.laurent_eq (e.follows G H), diag_comp]

def laurent : SplitEpi (g.laurent d p) where
  section_ := (p.changeIso (coordinates H)).hom ≫ (e.dyadic G H).section_ ≫
    ((coordinates (e.frame G H)).changeIso d).hom
  id := by
    rw [Category.assoc, Category.assoc, Coords.changeIso_laurent,
      ← Coords.laurent_changeIso (coordinates H) p, (e.dyadic G H).id_assoc]
    exact (p.changeIso _).hom_inv_id

theorem laurent_drop : (e.laurent G H d p).section_.Drop 0 := by
  have h : (e.dyadic G H).section_.Drop 0 := diag_drop _
  rw [show (0:ℝ) = 0 + (0 + 0) by simp]
  exact (p.changeIso_drop _).comp (h.comp ((coordinates _).changeIso_drop d))

end StraightEpic

namespace StraightSES
variable (e : StraightSES f g) (F : X.Frame) (G : Y.Frame) (H : Z.Frame)
  (c : X.Coords) (d : Y.Coords) (p : Z.Coords)

def frame : X.Frame where
  split a b := align₁ (F.split a b) (G.split a b) (e.split _ _) (e.first.tr_same a le_rfl)

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma follows [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X Y Z : Band C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (e : StraightSES f g) (F : X.Frame) (G : Y.Frame) (H : Z.Frame) :
    e.first.Follows (e.frame F G) (e.epic.frame G H) :=
  fun a b => aligned₁ _ _ _ (e.split _ _) (e.split _ _).zero
    (e.first.tr_same a le_rfl) (e.second.tr_same a le_rfl) (e.first.tr_same le_rfl b)

abbrev unit (i : ℤ) : Splitting (e.first.unit i) (e.second.unit i) := e.split _ _

local notation "x" => coordinates (e.frame F G)
local notation "y" => coordinates (e.epic.frame G H)
local notation "z" => coordinates H

lemma x_y : f.laurent x y = diag e.first.unit :=
  Hom.Fits.Follows.laurent_eq (e.follows F G H)

lemma y_z : g.laurent y z = diag e.second.unit :=
  Hom.Fits.Follows.laurent_eq (e.epic.follows G H)

private lemma diag_add {S : Shape} {a b : S.ι → C} (u v : ∀ i, a i ⟶ b i) :
    diag (fun i => u i + v i) = diag u + diag v :=
  ιCore_ext fun i => by rw [Preadditive.comp_add,ιCore_diag,ιCore_diag,ιCore_diag,
    coreMap_add,Preadditive.add_comp]

def dyadic : Splitting (f.laurent x y) (g.laurent y z) where
  r := diag fun i => (e.unit i).r
  s := diag fun i => (e.unit i).s
  zero := by
    simp [x_y, y_z, diag_comp, show ∀ i, _ from fun i => (e.unit i).zero]
    exact ιCore_ext fun i => by rw [ιCore_diag,coreMap_zero,Limits.zero_comp,Limits.comp_zero]
  i_r := by simp [x_y, diag_comp, Splitting.i_r]
  s_p := (e.epic.dyadic G H).id
  total := by simp [x_y, y_z, diag_comp, ← diag_add, Splitting.total]

def laurent : Splitting (f.laurent c d) (g.laurent d p) :=
  (e.dyadic F G H).retract
    (c.changeIso x).hom (d.changeIso y).hom (p.changeIso z).hom
    (Coords.changeIso x c).hom (Coords.changeIso y d).hom (Coords.changeIso z p).hom
    (Iso.hom_inv_id _) (Iso.hom_inv_id _) (Iso.hom_inv_id _)
    (by simp) (by simp) (by simp) (by simp)

theorem laurent_r_drop : (e.laurent F G H c d p).r.Drop 0 := by
  have h : (e.dyadic F G H).r.Drop 0 := diag_drop _
  rw [show (0:ℝ) = 0 + (0 + 0) by simp]
  exact (d.changeIso_drop _).comp (h.comp (Coords.changeIso_drop _ c))

end StraightSES
end Point

variable {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ}
  {X Y Z : I → Band C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
  {F : ∀ i, (X i).Frame} {G : ∀ i, (Y i).Frame} {H : ∀ i, (Z i).Frame}
  {c : ∀ i, (X i).Coords} {d : ∀ i, (Y i).Coords} {p : ∀ i, (Z i).Coords}

lemma tame_diag (hX : Tame T u X) (hY : Tame T u Y)
    (m : ∀ i (k : ℤ), (X i).LA.obj k ⟶ (Y i).LA.obj k)
    (h : ∀ (J : Type) (w : J → ℝ) (r : J → I), Poly w (fun j => u (r j)) →
      ∀ (k : J → ℤ), (Moderate w fun j => k j) →
      T.GoodMap w (fun j => m (r j) (k j))) :
    DSeq.Tame T u (fun i => (diag (m i) : (X i).LA ⟶ (Y i).LA)) := by
  let w (p : Σ _ : I, ℤ) := |u p.1| + ell p.2
  have hu : Poly w fun p => u p.1 := (Poly.refl _).of_le' fun _ =>
    le_add_of_nonneg_right (ell_nonneg _)
  have mk : Moderate w fun p => p.2 := (Poly.refl _).of_le' fun _ => by
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_nonneg_left (abs_nonneg _)
  exact .diag hX.LA hY.LA (h _ w Sigma.fst hu Sigma.snd mk)

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] [T.Law] in
lemma MapTest.onIdenticalSlot [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ}
    {X Y : I → Band C} {f : ∀ i, X i ⟶ Y i}
    (hf : MapTest T u f) (h : ∀ i, (f i).Fits 1)
    {k l : I → ℝ} (mk : Moderate u k) (ml : Moderate u l) :
    T.GoodMap u (fun i => (h i).same (k i) (l i)) :=
  hf.app mk ml mk ml (fun i => (h i).refl _) (fun i => (h i).refl _)

lemma Frame.Tame.coordinates (h : Frame.Tame T u F) :
    Coords.Tame T u (fun i => Tree.coordinates (F i)) :=
  fun _ _ r hr => Tree.test ((h.reindex r).mono hr)

namespace StraightEpic
variable (e : ∀ i, StraightEpic (g i))
    (hG : Frame.Tame T u G) (hH : Frame.Tame T u H)
    (hg : MapTame T u g)
    (he : ∀ (J : Type) (w : J → ℝ) (r : J → I), Poly w (fun j => u (r j)) →
      ∀ (k l : J → ℝ), Moderate w k → Moderate w l →
      T.GoodMap w (fun j => ((e (r j)).split (k j) (l j)).section_))
include hG hH hg he

lemma frame_tame : Frame.Tame T u (fun i => (e i).frame (G i) (H i)) := by
  intro J w r hr
  refine ⟨(hG r hr).obj, ?_⟩
  intro k l m mk ml mm a b
  have y := (hG r hr).split mk ml mm a b
  have z := (hH r hr).split mk ml mm a b
  have n := (hg r hr).onIdenticalSlot (fun j => (e (r j)).straight) mk mm
  have q := (hg r hr).onIdenticalSlot (fun j => (e (r j)).straight) ml mm
  have R := y.r.add (((n.comp z.r).sub (y.r.comp q)).comp (he _ _ _ hr _ _ ml mm))
  exact ⟨R, y.s.sub (y.s.comp (R.comp ((hG r hr).obj.tr ml mm mk mm a (fun _ => le_rfl))))⟩

lemma laurent_tame (hd : Coords.Tame T u d) (hp : Coords.Tame T u p) :
    DSeq.Tame T u (fun i => ((e i).laurent (G i) (H i) (d i) (p i)).section_) :=
  (hp.changeIso hH.coordinates hH).comp
    ((tame_diag hH.obj hG.obj (fun i k => ((e i).unit k).section_)
      (fun _ _ _ ht _ mk => he _ _ _ ht _ _ mk (mk.int_add (.const ..)))).comp
        ((frame_tame e hG hH hg he).coordinates.changeIso hd hG))

end StraightEpic

namespace StraightSES
variable (e : ∀ i, StraightSES (f i) (g i))
    (hF : Frame.Tame T u F) (hG : Frame.Tame T u G) (hH : Frame.Tame T u H)
    (hf : MapTame T u f) (hg : MapTame T u g)
    (he : ∀ (J : Type) (w : J → ℝ) (r : J → I), Poly w (fun j => u (r j)) →
      ∀ (k l : J → ℝ), Moderate w k → Moderate w l →
      Splitting.Tame T w (fun j => (e (r j)).split (k j) (l j)))
include hF hG hH hf hg he

lemma laurent_tame (hc : Coords.Tame T u c) (hd : Coords.Tame T u d) (hp : Coords.Tame T u p) :
    Splitting.HasLiteral T u
      (fun i => (e i).laurent (F i) (G i) (H i) (c i) (d i) (p i)) := by
  have h₁ : Frame.Tame T u (fun i => (e i).frame (F i) (G i)) := by
    intro J w r hr
    refine ⟨(hF r hr).obj, ?_⟩
    intro k l m mk ml mm a b
    have x := (hF r hr).split mk ml mm a b
    have y := (hG r hr).split mk ml mm a b
    have n := (hf r hr).onIdenticalSlot (fun j => (e (r j)).first) mk mm
    have R := n.comp (y.r.comp (he _ _ _ hr _ _ ml mm).r)
    exact ⟨R, x.s.sub (x.s.comp (R.comp ((hF r hr).obj.tr ml mm mk mm a (fun _ => le_rfl))))⟩
  have h₂ := StraightEpic.frame_tame (fun i => (e i).epic) hG hH hg
    (fun _ _ _ ht _ _ a b => (he _ _ _ ht _ _ a b).s)
  constructor
  · exact (hd.changeIso h₂.coordinates hG).comp
      ((tame_diag hG.obj hF.obj (fun i k => ((e i).unit k).r)
        (fun _ _ _ ht _ mk => (he _ _ _ ht _ _ mk (mk.int_add (.const ..))).r)).comp
          (h₁.coordinates.changeIso hc hF))
  · exact StraightEpic.laurent_tame (fun i => (e i).epic) hG hH hg
      (fun _ _ _ ht _ _ a b => (he _ _ _ ht _ _ a b).s) hd hp

end StraightSES

end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
