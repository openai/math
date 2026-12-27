module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Walls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Crown
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Size
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PaneSteady
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StaticExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Inset

/-!
# Sharp use of augmented panes

A fort is the data of an augmented pane with removals. We deduce:

* Concentration on cofaces of the pane, hence for the pane limit when
  long slabs have forts.
* Sharpness detector T: top cohomology of an augmented pane, split off
  top cohomology of compact residues on the block; and the projection
  kills the contributions from a larger block (if using its fort).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Sharp
open SharedCat Rect Category _root_.HomologicalComplex HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance_reducible] PIP.const

variable {p : Cfg} {C : Type*} [Category* C] [Abelian C]
variable {X : Raw p C} {x : Valid X} {J K : Finset ℝ} {I : Slabs}

structure Fort (x : Valid X) (J : Finset ℝ) (I : Slabs) where
  cube : Subsets J ⥤ C
  side : x.sight.pane J I ≅ (rim J).pull cube
  rem : Removals cube

namespace Fort

def pullRem (f : Subsets J ⥤ Subsets K)
    (e : ∀ ⦃i s t⦄, AddsFr i s t → AddsFr i (f.obj s) (f.obj t))
    {Y : Subsets K ⥤ C} (r : Removals Y) : Removals (f ⋙ Y) where
  r h := r.r (e h)
  retract _ := r.retract _
  naturality _ _ l := r.naturality _ _ (f.monotone l)

/-! ## Cofaces -/

private def graft {D : Finset ℝ} (ne : D.Nonempty) (J : Finset ℝ) :
    Subsets J ⥤ Faces (D ∪ J) :=
  (show Monotone (fun s : Subsets J => (⟨D ∪ s.val,
    Finset.union_subset_union le_rfl s.property, ne.mono Finset.subset_union_left⟩ :
      Faces (D ∪ J))) from (attachTo D J).monotone).functor

private lemma graft_adds {D : Finset ℝ} (ne : D.Nonempty) (d : Disjoint D J)
    {i : ℝ} {s t : Subsets J} (h : AddsFr i s t) :
    AddsFr i (rim _ ((graft ne J).obj s)) (rim _ ((graft ne J).obj t)) := by
  have hd : i ∉ D := fun j => Finset.disjoint_left.mp d j h.mem_base
  change Adds i (D ∪ s.val) (D ∪ t.val)
  refine ⟨by simp [hd, h.notMem], ?_⟩
  simp only [Finset.mem_union, h.mem_iff]
  tauto

private lemma coface {D : Finset ℝ} (b : Fort x (D ∪ J) I)
    (ne : D.Nonempty) (d : Disjoint D J) (n : ℤ) (hn : n < J.card) :
    ((cubeFr J).cochain (graft ne J ⋙ x.paneD (D ∪ J) I)).ExactAt n :=
  (((pullRem (graft ne J ⋙ (rim _).functor) (fun _ _ _ h => graft_adds ne d h) b.rem).map
    PIP.const).exactAt n hn).of_iso
      ((cubeFr J).cochainFunctor.mapIso (Functor.isoWhiskerLeft (graft ne J)
        (Functor.isoWhiskerRight b.side.symm PIP.const)))

theorem cofaces_A [fl : Flooring p] {A : Set ℝ}
    (forts : ∀ {J : Finset ℝ}, ↑J ⊆ A → ∀ I, p.Broad I → Nonempty (Fort x J I)) :
    Cofaces x.A A := by
  intro D J ne d sd sj n hn
  have inside : ↑(D ∪ J) ⊆ A := by simpa using Set.union_subset sd sj
  let H := homologyFunctor (PIP C) (ComplexShape.up ℤ) n
  have : PreservesLimitsOfShape ℝᵒᵖ H := HomologyLimit.preserves_of_exact n
  let F := (Functor.whiskeringLeft _ _ (PIP C)).obj (graft ne J) ⋙
    ((cubeFr J).cochainFunctor ⋙ H)
  let z := isLimitOfPreserves F (x.pnLimit (D ∪ J))
  rw [exactAt_iff_isZero_homology]
  change IsZero (F.mapCone (x.pnCone (D ∪ J))).pt
  rw [IsZero.iff_id_eq_zero]
  refine z.hom_ext fun t => ?_
  obtain ⟨a, ha⟩ := p.exists_prefix
  let c := max a t.unop
  have w : p.Broad (p.paneSlab c) :=
    fun i => Cfg.Long.of_le p (K := p.paneSlab a i) ⟨le_rfl, le_max_left ..⟩ (ha i)
  obtain ⟨b⟩ := forts inside _ w
  have h : IsZero ((x.pnTower (D ∪ J) ⋙ F).obj (Opposite.op c)) :=
    (b.coface ne d n hn).isZero_homology
  let f := (homOfLE (show t.unop ≤ c from le_max_right ..)).op
  rw [id_comp, zero_comp, ← (F.mapCone _).w f,
    h.eq_of_src (CategoryTheory.Functor.map _ f) 0, comp_zero]

/-! ## The detector -/

variable (b : Fort x J I)

abbrev Cfs := b.cube ⋙ PIP.const

/-- The top panel cohomology (including augmentation). -/
abbrev T := crest b.Cfs

variable [fl : Flooring p] (h : p.level ≤ I.lo)

private def toRim : faceIncl J ⋙ x.R ⟶ (rim J).pull b.Cfs :=
  Functor.whiskerLeft _ x.RA ≫ x.paneπ J h ≫ Functor.whiskerRight b.side.hom PIP.const

private def detect : (co J).obj x.R ⟶ (cubeFr J).cochain b.Cfs :=
  (simplex J).cochainMap (b.toRim h) ≫ (rim J).incl _ (rim_upper _)

private lemma detect_π (n : ℤ) (s : Faces J) :
    (b.detect h).f n ≫ (cubeFr J).π b.Cfs n (rim J s) =
      faceCochain.π 0 J x.R n s ≫ (b.toRim h).app s :=
  (assoc (((simplex J).cochainMap (b.toRim h)).f n) (((rim J).incl b.Cfs (rim_upper _)).f n) _).trans
    ((_ ≫= (rim J).incl_π b.Cfs (rim_upper _) n s).trans
      ((simplex J).cochainMap_π (b.toRim h) n s))

private lemma aux {D : Type*} [Category* D] {W X Y Z : D} {u : W ⟶ X} {v : X ⟶ Y}
    {i : Y ⟶ W} (e : i ≫ u ≫ v = 𝟙 _) (d : Y ≅ Z) :
    ∃ g, g ≫ u ≫ v ≫ d.hom = 𝟙 _ :=
  ⟨d.inv ≫ i, by rw [assoc, ← assoc u, ← assoc i, e, id_comp, Iso.inv_hom_id]⟩

private lemma rim_split (nj : J.Nonempty) :
    ∃ g, g ≫ (b.toRim h).app ⟨J, le_rfl, nj⟩ = 𝟙 _ := by
  obtain ⟨i, e, -⟩ := x.liftCell (I.plate J nj) (fun i _ => h i)
  let d := PIP.const.mapIso (b.side.app ⟨J, le_rfl, nj⟩)
  exact aux e d

private lemma lift_aux {D : Type*} [Category* D] {A B X Y : D}
    {f : A ⟶ B} {u : X ⟶ Y} {p : A ⟶ X} {q : B ⟶ Y} {j : Y ⟶ B} {i : X ⟶ A}
    {g : Y ⟶ X}
    (sq : f ≫ q = p ≫ u) [Mono q] (ip : i ≫ p = 𝟙 _) (jq : j ≫ q = 𝟙 _) (e : g ≫ u = 𝟙 _) :
    ∃ h, h ≫ f = j :=
  ⟨g ≫ i, (cancel_mono q).mp (by rw [jq, assoc, sq, assoc, ← assoc i, ip, id_comp, e])⟩

private lemma detect_lift (nj : J.Nonempty) :
    ∃ g, g ≫ (b.detect h).f J.card = (cubeFr J).ι b.Cfs J.card (peak J) := by
  let s : Faces J := ⟨J, le_rfl, nj⟩
  obtain ⟨g, e⟩ := b.rim_split h nj
  have := (CubeFr.solo_self J).isIso_π b.Cfs
  exact lift_aux (q := (cubeFr J).π b.Cfs J.card (peak J)) (b.detect_π h _ s)
    ((simplex J).ι_π (faceIncl J ⋙ x.R) (Simplex.solo_self J nj).deg)
    ((cubeFr J).ι_π b.Cfs (CubeFr.solo_self J).deg) e

private lemma detect_split (nj : J.Nonempty) :
    ∃ g, g ≫ homologyMap (b.detect h) J.card = 𝟙 _ := by
  have k : ((co J).obj x.R).IsStrictlyLE J.card :=
    Simplex.isStrictlyLE J (faceIncl J ⋙ x.R)
  obtain ⟨f, e⟩ := b.detect_lift h nj
  obtain ⟨w, -, q⟩ := crown_section (b.rem.map PIP.const)
  refine ⟨w ≫ f ≫ topClass k, ?_⟩
  rw [assoc, assoc, topClass_map k (CubeFr.isStrictlyLE J b.Cfs),
    ← assoc f, e]
  exact q

/-! ## Subblocks -/

def region (l : K ⊆ J) : Cell.FaceMap (cubeFr K) (cubeFr J) where
  toFun s := ⟨s.val, s.property.trans l⟩
  mono := fun _ _ m => m
  deg _ := rfl
  inc _ := rfl
  bij t := by
    refine ⟨fun _ m => m,
      fun _ _ _ _ e => Subtype.ext (congrArg (fun z : Subsets J => z.val) e),
      fun s m => ⟨⟨s.val, le_trans m t.property⟩, m, rfl⟩⟩

def sub (l : K ⊆ J) : Fort x K I where
  cube := (region l).functor ⋙ b.cube
  side := Functor.isoWhiskerLeft (simplexFaceMap l).functor b.side
  rem := pullRem _ (fun _ _ _ e => e) b.rem

private lemma test {D : Type*} [Category* D] {M N P Q R S : D}
    {a : M ⟶ N} {b : M ⟶ P} {c : N ⟶ Q} {d : P ⟶ Q}
    {e : Q ⟶ S} {f : N ⟶ R} {g : R ⟶ S} {j : M ⟶ R} {k : P ⟶ S}
    (ce : c ≫ e = f ≫ g) (af : a ≫ f = j) (de : d ≫ e = k) (bk : b ≫ k = j ≫ g) :
    (a ≫ c) ≫ e = (b ≫ d) ≫ e := by
  rw [assoc, assoc, ce, ← assoc, af, de, bk]

private lemma detect_sub (l : K ⊆ J) :
    (faceRes 0 l).app x.R ≫ (b.sub l).detect h =
      b.detect h ≫ (region l).res b.Cfs := by
  ext n : 1
  refine (cubeFr K).π_ext (b.sub l).Cfs ?_
  rintro ⟨s, hs⟩ ds
  rcases s.eq_empty_or_nonempty with rfl | ne
  · have k : ((co J).obj x.R).IsStrictlyGE 1 :=
      Simplex.isStrictlyGE J (faceIncl J ⋙ x.R)
    change (0 : ℤ) = n at ds
    exact (((co J).obj x.R).isZero_of_isStrictlyGE 1 n (by omega)).eq_of_src ..
  · let t : Faces K := ⟨s, hs, ne⟩
    exact test ((b.sub l).detect_π h n t) (faceCochain.faceRes_π 0 x.R l n t)
      ((region l).res_π b.Cfs n (rim K t)) (b.detect_π h n (simplexFaceMap l t))

include h in
/-- The sharpness detector on a subblock of a fort is split off the
compact top cohomology; and this projection kills restriction. -/
theorem detector (l : K ⊂ J) (nk : K.Nonempty) :
    ∃ (i : (b.sub l.1).T ⟶ (coH K K.card).obj x.R)
      (p : (coH K K.card).obj x.R ⟶ (b.sub l.1).T),
      i ≫ p = 𝟙 _ ∧ (resH l.1 K.card).app x.R ≫ p = 0 := by
  obtain ⟨i, e⟩ := (b.sub l.1).detect_split h nk
  refine ⟨i, homologyMap ((b.sub l.1).detect h) K.card, e, ?_⟩
  have a := (b.rem.map PIP.const).exactAt (K.card : ℤ)
    (Int.ofNat_lt.mpr (Finset.card_lt_card l))
  refine (homologyMap_comp ((faceRes 0 l.1).app x.R) ((b.sub l.1).detect h) K.card).symm.trans ?_
  exact (congrArg (fun f => homologyMap f (K.card : ℤ)) (b.detect_sub h l.1)).trans
    ((homologyMap_comp _ _ _).trans
      ((a.isZero_homology.eq_of_tgt (homologyMap (b.detect h) K.card) 0 =≫ _).trans zero_comp))

/-- A way to place a summand in the last cell to survive in T. -/
def Stows (Z : C) : Prop :=
  ∃ (i : Z ⟶ b.cube.obj (peak J)) (p : b.cube.obj (peak J) ⟶ Z),
    i ≫ p = 𝟙 _ ∧ ∀ ⦃j s⦄ (e : AddsFr j s (peak J)), i ≫ b.rem.r e = 0

omit fl in
theorem Stows.survive {Z : C} (k : b.Stows Z) :
    Nonempty (Retract Z (crest b.cube)) := by
  obtain ⟨i,p,e,h⟩ := k
  obtain ⟨s,proj,-⟩ := crown_section b.rem
  refine ⟨⟨i ≫ crown b.cube, s ≫ p, ?_⟩⟩
  rw [assoc, ← assoc _ s, proj, ← assoc, fixed _ _ h, e]

abbrev foot := b.cube.obj ⟨∅, Finset.empty_subset _⟩

end Fort

/-- Large rectangles containing many copies of L in cube cohomology.

Use a common slab on all axes with space for k+1 long bands.
Restriction to a smaller block J furnishes k^|J| copies.

For `detector` also request containment above the floor. -/
def Payload (x : Valid X) (A : Set ℝ) (L : C) : Prop :=
  ∀ J K : Finset ℝ, J.Nonempty → ∀ l : J ⊂ K, ↑K ⊆ A →
    ∀ (I : Slab) (k : ℕ), b₀ * (k + 1 : ℝ) < Real.exp I.hi - Real.exp I.lo →
      ∃ c : Fort x K I.flat, Nonempty (L ≅ c.foot) ∧ (c.sub l.1).Stows (copies L (k ^ J.card))

end BSD.P4.Sharp

end OAI.NumberTheory.BirchSwinnertonDyer
