module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Lease
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Layout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBaseChange


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open SharedCat Rect P3.Stars

variable {n : ℕ} {K : Ridge n} {p : Cfg} {C : Type*} [Category* C] [Abelian C]
variable {r : Rate p}

attribute [local instance] Abelian.hasFiniteBiproducts
open Log Category _root_.HomologicalComplex HomologicalComplex

variable {D : Type*} [Category* D] [Preadditive D]

namespace Reel

abbrev Diagram (l : Finset ℝ) (D : Type*) [Category* D] := Faces l ⥤ D

abbrev patch (l : Finset ℝ) := (simplex l).offset 0

abbrev left (l b) : Cell.FaceMap (patch l) (patch (l ∪ b)) :=
  (simplexFaceMap Finset.subset_union_left).offset 0

abbrev right (l b) : Cell.FaceMap (patch b) (patch (l ∪ b)) :=
  (simplexFaceMap Finset.subset_union_right).offset 0

variable {l b : Finset ℝ} {i : ℤ}

abbrev lhs (X : Diagram (l ∪ b) D) := (left l b).functor ⋙ X
abbrev rhs (X : Diagram (l ∪ b) D) := (right l b).functor ⋙ X

section

variable [HasFiniteBiproducts D]

abbrev ch (X : Diagram l D) := (patch l).cochain X

def point {X : Diagram l D} {Y : Diagram b D} (P : ch X ⟶ ch Y)
    (n : ℤ) (s : Faces l) (t : Faces b) : X.obj s ⟶ Y.obj t :=
  (patch l).ι X n s ≫ P.f n ≫ (patch b).π Y n t

variable (F : D ⥤ C) [F.Additive]

abbrev hatch (X : Diagram l D) :
    (F.mapHomologicalComplex _).obj (ch X) ≅ ch (X ⋙ F) :=
  (patch l).cochainIso F X

def reel {X : Diagram l D} {Y : Diagram b D} (P : ch X ⟶ ch Y) :
    ch (X ⋙ F) ⟶ ch (Y ⋙ F) :=
  (hatch F X).inv ≫ (F.mapHomologicalComplex _).map P ≫ (hatch F Y).hom

lemma point_reel {X : Diagram l D} {Y : Diagram b D} (P : ch X ⟶ ch Y)
    (n s t) : point (reel F P) n s t = F.map (point P n s t) := by
  unfold point reel

  have hin : (patch l).ι (X ⋙ F) n s = F.map ((patch l).ι X n s) ≫ (hatch F X).hom.f n :=
    ((patch l).map_ι_cochainComparison F X n s).symm
  erw [hin, assoc, ← assoc ((hatch F X).hom.f n), ← comp_f, Iso.hom_inv_id_assoc, comp_f, assoc,
    hatch, Cell.cochainIso_hom_π, F.map_comp, F.map_comp]
  rfl

variable {X : Diagram l D} {Y : Diagram b D}

lemma reel_comp {k} {Z : Diagram k D} (P : ch X ⟶ ch Y) (Q : ch Y ⟶ ch Z) :
    reel F (P ≫ Q) = reel F P ≫ reel F Q := by simp [reel]

lemma reel_homotopy {P Q : ch X ⟶ ch Y} (h : Homotopy P Q) (i) :
    homologyMap (reel F P) i = homologyMap (reel F Q) i := by
  simp only [reel, homologyMap_comp, (F.mapHomotopy h).homologyMap_eq]

lemma reel_quasi (P : ch X ⟶ ch Y)
    (h : QuasiIsoAt ((F.mapHomologicalComplex _).map P) i) :
    QuasiIsoAt (reel F P) i := by
  unfold reel; infer_instance

lemma reel_res (a : Cell.FaceMap (patch b) (patch l)) :
    reel F (a.res X) = a.res (X ⋙ F) := by
  rw [reel, Iso.inv_comp_eq]
  exact a.compare_res F X

end

abbrev Relation (X : Diagram (l ∪ b) C) :=
  ∀ s t, ((lhs X).obj s ⟶ (rhs X).obj t) → Prop

/-- Factorization at the indicated cohomological test, with
a pointwise restriction on all matrix entries. -/
structure Grip (X : Diagram (l ∪ b) C) (i : ℤ) (E : Relation X) : Prop where
  quasi : QuasiIsoAt ((left l b).res X) i
  arm : ∃ P : ch (lhs X) ⟶ ch (rhs X),
    homologyMap ((left l b).res X ≫ P) i = homologyMap ((right l b).res X) i ∧
    ∀ n s t, E s t (point P n s t)

lemma converted [HasFiniteBiproducts D] (X : Diagram (l ∪ b) D) (F : D ⥤ C) [F.Additive]
    (P : ch (lhs X) ⟶ ch (rhs X))
    (q : QuasiIsoAt ((F.mapHomologicalComplex _).map ((left l b).res X)) i)
    (h : Homotopy ((left l b).res X ≫ P) ((right l b).res X))
    (E : Relation (X ⋙ F)) (entry : ∀ n s t, E s t (F.map (point P n s t))) :
    Grip (X ⋙ F) i E := by
  refine ⟨?_, reel F P, ?_, fun n s t => ?_⟩
  · rw [← reel_res]
    exact reel_quasi F _ q
  · erw [← reel_res, ← reel_res, ← reel_comp]
    exact reel_homotopy F h i
  · erw [point_reel F P]
    exact entry ..

structure Click (i : ℤ) {A L U R B : VC C}
    (f : A ⟶ L) (u : U ⟶ L) (v : U ⟶ R) (g : R ⟶ B) : Prop where
  quasi : QuasiIsoAt u i
  matcharm : ∃ p, homologyMap u i ≫ p = homologyMap v i ∧
    homologyMap f i ≫ p ≫ homologyMap g i = 0

lemma clicks (X : Track n (VC C)) (h : ∀ j, Click i (X.map (.f j))
    (X.map (.back j)) (X.map (.next j)) (X.map (.g j))) :
    Van 1 (H X i) := by
  refine Van.one (fun j => (quasiIsoAt_iff_isIso_homologyMap ..).mp (h j).quasi) (fun j => ?_)
  obtain ⟨p, a, b⟩ := (h j).matcharm
  exact Back.block _ _ p a b

lemma cut {A L : Diagram l C} {R B : Diagram b C} (P : ch L ⟶ ch R)
    (f : A ⟶ L) (g : R ⟶ B)
    (z : ∀ n s t, f.app s ≫ point P n s t ≫ g.app t = 0) :
    (patch l).cochainMap f ≫ P ≫ (patch b).cochainMap g = 0 := by
  ext n
  refine Cell.ι_ext _ _ (fun s _ => Cell.π_ext _ _ (fun t _ => ?_))
  simpa [Cell.ι_cochainMap_assoc, Cell.cochainMap_π, point] using z n s t

def Snaps (i : ℤ) (X : Diagram (l ∪ b) C)
    {A L : Diagram l C} {R B : Diagram b C}
    (f : A ⟶ L) (u : lhs X ⟶ L) (v : rhs X ⟶ R) (g : R ⟶ B) : Prop :=
  Click i ((Cell.FaceMap.id _).resWith (X := A) f) ((left l b).resWith u)
    ((right l b).resWith v) ((Cell.FaceMap.id _).resWith (X := R) g)

lemma snap {X : Diagram (l ∪ b) C} {E : Relation X} (gr : Grip X i E)
    {A : Diagram l C} {B : Diagram b C}
    (f : A ⟶ lhs X) (u : lhs X ⟶ lhs X) (v : rhs X ⟶ rhs X) (g : rhs X ⟶ B)
    (hu : ∀ s, u.app s = 𝟙 _) (hv : ∀ t, v.app t = 𝟙 _)
    (z : ∀ s t a, E s t a → f.app s ≫ a ≫ g.app t = 0) :
    Snaps i X f u v g := by
  erw [Snaps, show u = 𝟙 _ from NatTrans.ext (funext hu), show v = 𝟙 _ from NatTrans.ext (funext hv),
    Cell.FaceMap.resWith_id, Cell.FaceMap.resWith_id,
    Cell.FaceMap.id_resWith, Cell.FaceMap.id_resWith]
  obtain ⟨P, e, h⟩ := gr.arm
  exact ⟨gr.quasi, homologyMap P _, by rwa [← homologyMap_comp], by
    rw [← homologyMap_comp, ← homologyMap_comp, cut P f g (fun _ s t => z s t _ (h ..)),
      homologyMap_zero]⟩

variable {v : Lists n}

def Hits (Y : Pan (ridge v) C) (i : ℤ) (j : Fin n) : Prop :=
  Snaps (l := v j.castSucc) (b := v j.succ) (A := Y.node (.base j.castSucc))
    (R := Y.node (.right j)) i (Y.node (.both j)) (Y.edge (.f j))
    (Y.edge (.back j)) (Y.edge (.next j)) (Y.edge (.g j))

lemma hits (Y : Pan (ridge v) C) (h : ∀ j, Hits Y i j) :
    Van 1 (H Y.route i) :=
  clicks _ fun j => h j

end Reel

open Reel P3.Global

universe a
variable {I : Type} {R : Type a} [Ring R] {σ : Supports I R} {s : PathShape I n}

/-! ### Catch: grip with two-block support -/

abbrev fullRing (σ : Supports I R) (c d e : Block I) :=
  σ.R (c.s ∪ d.s ∪ e.s)

abbrev overFull (σ : Supports I R) (c d e : Block I) :=
  RawOver (fullRing σ c d e)

variable {l b : Finset ℝ}

def Bleeds (σ : Supports I R) (c d e : Block I)
    (X : Diagram (l ∪ b) (overFull σ c d e))
    (F : overFull σ c d e ⥤ Seats.{a}) : Relation (X ⋙ F) :=
  fun s t g => ∃ f : (lhs X).obj s ⟶ (rhs X).obj t, g = F.map f ∧
    ∀ i j, f.raw.matrix i j ∈ twoSpan σ c d e

/-- Caught: with twoSpan support after evaluation. -/
def Catch (σ : Supports I R) (c d e : Block I)
    (X : Diagram (l ∪ b) (overFull σ c d e)) (i : ℤ) : Prop :=
  ∀ (F : overFull σ c d e ⥤ Seats.{a}) [F.Additive],
    Grip (X ⋙ F) i (Bleeds σ c d e X F)

lemma caught {c d e : Block I} (X : Diagram (l ∪ b) (overFull σ c d e)) {i}
    (h : Catch σ c d e X i) (F : overFull σ c d e ⥤ Seats.{a}) [F.Additive]
    {A : Diagram l Seats.{a}} {B : Diagram b Seats.{a}}
    (f : A ⟶ lhs (X ⋙ F)) (u : lhs (X ⋙ F) ⟶ lhs (X ⋙ F))
    (v : rhs (X ⋙ F) ⟶ rhs (X ⋙ F)) (g : rhs (X ⋙ F) ⟶ B)
    (hu : ∀ s, u.app s = 𝟙 _) (hv : ∀ t, v.app t = 𝟙 _)
    (z : ∀ s t (a : (lhs X).obj s ⟶ (rhs X).obj t),
      (∀ i j, a.raw.matrix i j ∈ twoSpan σ c d e) →
      f.app s ≫ F.map a ≫ g.app t = 0) :
    Snaps i (X ⋙ F) f u v g :=
  snap (h F) f u v g hu hv (by rintro s t _ ⟨a, rfl, h⟩; exact z s t a h)

namespace Print

variable {v : Lists n} {Q : Quilt (ridge v) p} (X : Print σ s Q)

@[instance_reducible]
def joint (j : Fin n) :
    Diagram (v j.castSucc ∪ v j.succ)
      (overFull σ (s.v j.castSucc) (s.a j) (s.v j.succ)) :=
  X.border (.both j) ⋙ RawOver.enlarge
    (σ.mono (Set.union_subset_union_left _ Set.subset_union_left))

def Grabs (i : ℤ) (j : Fin n) : Prop :=
  Catch σ _ _ _ (X.joint j) i

lemma hits (W : Walk σ s) (j) {i} (h : X.Grabs i j) :
    Hits (X.pan W) i j := by
  exact caught _ h (charge (W.link j).N) (A := (X.pan W).node (.base j.castSucc))
    ((X.pan W).edge (.f j)) ((X.pan W).edge (.back j))
    ((X.pan W).edge (.next j)) ((X.pan W).edge (.g j))
    (fun _ => W.take_back _ _) (fun _ => W.take_next _ _)
    (fun s t => annul (W.link j) (X := (X.border (.left j)).obj s)
      (Z := (X.border (.right j)).obj t))

theorem snow (W : Walk σ s) (m) (h : ∀ i ≤ m, ∀ j, X.Grabs i j) :
    Snow 1 m (X.pan W) :=
  fun i hi => Reel.hits _ fun j => X.hits W j (h i hi j)

end Print


open Snake

theorem of_factor {R₀ : Type*} [Ring R₀] {S U V : Subring R₀} {c d e : Block I}
    (G : RawOver S ⥤ overFull σ c d e) [G.Additive]
    (support : ∀ {X Y : RawOver S} (f : X ⟶ Y), (∀ k m, f.raw.matrix k m ∈ orderedSpan U V) →
      (∀ k m, (G.map f).raw.matrix k m ∈ twoSpan σ c d e))
    (X : Diagram (l ∪ b) (RawOver S)) (i : ℤ)
    (factor : Nonempty (Factorization 0 (L := l) (B := b)
      Finset.subset_union_left Finset.subset_union_right X U V))
    (q : ∀ (F : RawOver S ⥤ Seats.{a}) [F.Additive],
      QuasiIsoAt ((F.mapHomologicalComplex _).map ((left l b).res X)) i) :
    Catch σ c d e (X ⋙ G) i := by
  intro F _
  obtain ⟨z⟩ := factor
  exact converted X (G ⋙ F) z.P (q (G ⋙ F)) z.homotopy (Bleeds σ c d e (X ⋙ G) F)
    fun n s t => ⟨G.map (point z.P n s t), rfl, support _ (z.factor n s t)⟩

end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
