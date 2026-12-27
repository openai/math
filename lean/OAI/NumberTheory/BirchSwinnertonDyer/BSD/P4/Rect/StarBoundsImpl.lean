module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SpotBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Meromorphic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pointwise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.RootStrict.Laurent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.BandBounds

/-!
# Passing the tests to meromorphic, Laurent systems

* Finite-spot paid stages with fixed cutoff: guards pass to
  colimits with the guard shift absorbed. Combine with epicity
  from shrinking to get actual subdivision.
* Take a second colimit to allow arbitrary cutoff.
* Combine Laurent systems as a finite sum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits SharedCat Tail P3.Stars Filter

universe v
variable {p : Cfg} {C D : Type*} [Category.{v} C] [Abelian C]
  [Category* D] [Abelian D]
  {X : Raw p C} {r : Rate p}

lemma StarTests.of_pointwise {u} {J : Type*} [Category* J]
    {S : Subtype u ⥤ J ⥤ D}
    (h : ∀ j, StarTests X (S ⋙ (evaluation _ _).obj j)) :
    StarTests X S where
  toSubdivision := .of_pointwise fun j => (h j).toSubdivision
  shrink := .of_pointwise fun j => (h j).shrink
  insert k _ l a := .of_pointwise fun j => (h j).insert k l a

variable {u : Scene → Prop}

section
variable {J : Type} [SmallCategory J]
    {S : Subtype u ⥤ J ⥤ D} {T : Subtype u ⥤ D}
    (l : ∀ j, S ⋙ (evaluation _ _).obj j ⟶ T)
    (w : ∀ s {i j} (f : i ⟶ j), (S.obj s).map f ≫ (l j).app s = (l i).app s)

def boundsCocone (s) : Cocone (S.obj s) where
  pt := T.obj s
  ι := {
    app j := (l j).app s
    naturality _ _ f := (w s f).trans (Category.comp_id _).symm
  }

def boundsIso [HasColimitsOfShape J D] (c : ∀ s, IsColimit (boundsCocone l w s)) :
    S ⋙ colim ≅ T :=
  NatIso.ofComponents
    (fun s => (colimit.isColimit _).coconePointUniqueUpToIso (c s)) (by
      intro s t f
      change colim.map (S.map f) ≫ colimit.desc _ (boundsCocone l w t) =
        colimit.desc _ (boundsCocone l w s) ≫ T.map f
      apply colimit.hom_ext
      intro j
      erw [colimit.ι_map_assoc, colimit.ι_desc_assoc, colimit.ι_desc]
      exact (l j).naturality f)

end

attribute [local instance] Abelian.hasFiniteBiproducts

local instance boundsAdditiveColim {J : Type} [SmallCategory J] [HasColimitsOfShape J D]
    [HasExactColimitsOfShape J D] : (colim (J := J) (C := D)).Additive :=
  Functor.additive_of_preserves_binary_products _

lemma StarTests.of_parts {I : Type} [Finite I]
    {S : I → Subtype u ⥤ D} {T : Subtype u ⥤ D} (P : Parts S T)
    (h : ∀ i, StarTests X (S i)) : StarTests X T := by
  let Y := (Discrete.functor S).flip
  let l (i : Discrete I) : Y ⋙ (evaluation _ _).obj i ⟶ T := P.ι i.as
  have w : ∀ s {i j} (f : i ⟶ j), (Y.obj s).map f ≫ (l j).app s = (l i).app s := by
    intro s i j f
    obtain rfl : i = j := Discrete.ext (Discrete.eq_of_hom f)
    rw [show f = 𝟙 _ from Subsingleton.elim .., (Y.obj s).map_id, Category.id_comp]
  have t : StarTests X Y := .of_pointwise fun i => h i.as
  refine (t.post colim).iso (boundsIso l w fun s => ?_)
  let Q := P.map ((evaluation _ _).obj s)
  exact {
    desc c := Q.desc (fun i => c.ι.app ⟨i⟩)
    fac _ i := Q.ι_desc _ i.as
    uniq c _ e := Q.ι_ext fun i => (e ⟨i⟩).trans (Q.ι_desc (fun i => c.ι.app ⟨i⟩) i).symm
  }

namespace Valid

variable (x : Valid X)

lemma lv_tests_impl (v) : StarTests X (x.lv v) where
  toSubdivision := (x.bl_basic v le_rfl).subdivision
  shrink := (x.bl_basic v le_rfl).acyclicShrink
  insert h _ l a := (x.bl_insert v l h a).acyclicInsert

lemma l_tests_impl : StarTests X x.l :=
  .of_parts x.lParts x.lv_tests_impl

/-- Sections at fixed cutoff, defined on fixed-root spots. -/
@[instance_reducible]
def restricted (q : Spot p) (c : ℝ) : q.Stars ⥤ IP C where
  obj s := x.gc (q.play s) c
  map f := x.gcMap (q.elem f).le (Aster.canSwitch_same (q.elem f).2 le_rfl)
  map_id _ := x.gcMap_id _ _
  map_comp _ _ := (x.gcMap_comp ..).symm

variable (q : Spot p)

def restrictedIn (c) : x.restricted q c ⟶ (restrict q.ok).obj x.g where
  app _ := x.gcIn _ _
  naturality _ _ f :=
    (x.gcIn_map (q.elem f).le (Aster.canSwitch_same (q.elem f).2 le_rfl)).symm

def restrictedMap {c d} (cd : c ≤ d) : x.restricted q c ⟶ x.restricted q d where
  app _ := x.gcMap le_rfl (Aster.canSwitch_same rfl cd)
  naturality _ _ f :=
    (x.gcMap_comp _ _ (Aster.canSwitch_same (q.elem f).2 le_rfl) _
      (Aster.canSwitch_same (q.elem f).2 cd)).trans
        (x.gcMap_comp _ _ _ (Aster.canSwitch_same (q.elem f).2 le_rfl)
          (Aster.canSwitch_same (q.elem f).2 cd)).symm

end Valid

lemma shrink_colim {J : Type} [SmallCategory J] [HasColimitsOfShape J D]
    [HasExactColimitsOfShape J D] (F : J ⥤ Subtype u ⥤ D)
    (h : ∀ j, AcyclicShrink (F.obj j)) :
    AcyclicShrink (F.flip ⋙ colim) :=
  (AcyclicShrink.of_pointwise (X := F.flip) h).post _

lemma insert_colim {J : Type} [SmallCategory J] [HasColimitsOfShape J D]
    [HasExactColimitsOfShape J D] (F : J ⥤ Subtype u ⥤ D)
    (h : ∀ j, AcyclicInsert (F.obj j) p.span p.bw) :
    AcyclicInsert (F.flip ⋙ colim) p.span p.bw :=
  (AcyclicInsert.of_pointwise (X := F.flip) h).post _

namespace Strong

variable (h : Strong X r) {q : Spot p} {c : ℝ} {a : PVec p} (ha : q.Paid r c a)

def upperDiagram : Set.Ici a ⥤ q.Stars ⥤ IP C where
  obj b := h.upper (ha.mono b.property) ⋙ IP.const
  map f := Functor.whiskerRight (h.raise _ f.le) IP.const
  map_id b := by
    ext s
    exact (congrArg IP.const.map (h.carry_id _ _ _)).trans (IP.const.map_id _)
  map_comp {b d e} f g := by
    ext s
    have hb := ha.mono b.property s
    exact (congrArg IP.const.map (h.carry_carry (hb.inc f.le)
      ((hb.mono f.le).inc g.le) (hb.inc (f.le.trans g.le))).symm).trans (IP.const.map_comp _ _)

attribute [local instance_reducible] upperDiagram IP.const

def legs (b : Set.Ici a) :
    (h.upperDiagram ha).obj b ⟶ h.valid.restricted q c where
  app s := h.valid.highGc (q.play s) c b
  naturality _ _ f := (h.valid.highGc_map h ((ha.mono b.property).go f)).symm

def upperIso : (h.upperDiagram ha).flip ⋙ colim ≅ h.valid.restricted q c :=
  boundsIso (S := (h.upperDiagram ha).flip) (h.legs ha) (fun _ _ _ f => h.valid.highGc_inc _ _ f.le) (fun s =>
    Valid.filteredCocone _ (fun b => h.valid.highGc_mono _ _ b) fun e =>
      h.valid.gc_ext' (by
        filter_upwards [eventually_ge_atTop a] with b hb
        exact e ⟨b,hb⟩))

variable [Finite q.Stars]

lemma upper_shrink : AcyclicShrink ((h.upperDiagram ha).flip ⋙ colim) :=
  shrink_colim _ fun b => (h.shrink q (ha.mono b.property)).post IP.const

lemma upper_subdivision : Subdivision ((h.upperDiagram ha).flip ⋙ colim) where
  empty s e := colim.map_isZero ((Functor.isZero_iff _).mpr fun b =>
    IP.const.map_isZero (h.high_dead (q.play s) c b e))
  pullback t w := by
    apply Guard.pullback _ (Spot.cut_top_epi t w (h.upper_shrink ha))
    let shift : Set.Ici a ⥤ Set.Ici a := {
      obj b := ⟨_, le_trans b.property (r.le_shift t _)⟩
      map {b d} f := homOfLE (show b.val + _ ≤ d.val + _ from add_le_add_left (show b.val ≤ d.val from f.le) _)
    }
    let n : 𝟭 _ ⟶ shift := { app b := homOfLE (r.le_shift t _) }
    exact guard_cut_id_colimit t w n fun b =>
      guard_cut_whisker t w IP.const (h.guard q (ha.mono b.property) t w)

end Strong

namespace Valid

variable (x : Valid X) (q : Spot p)

lemma restricted_tests (c) : StarTests X (x.restricted q c) := by
  apply Spot.tests_of_finite
  · intro q' _ _
    obtain ⟨a,ha⟩ := (q'.eventually_paid x.rate c).exists
    exact (x.spec.upper_subdivision ha).transport (x.spec.upperIso ha)
  · intro q' _ _
    obtain ⟨a,ha⟩ := (q'.eventually_paid x.rate c).exists
    exact (x.spec.upper_shrink ha).transport (x.spec.upperIso ha)
  · intro r A h q' _ _ s
    obtain ⟨a,ha⟩ := (q'.eventually_paid r c).exists
    exact (insert_colim (h.upperDiagram ha) fun b =>
      (h.insert_upper q' s (ha.mono b.property)).post IP.const).transport (h.upperIso ha)

def restrictedDiagram : ℝ ⥤ q.Stars ⥤ IP C where
  obj := x.restricted q
  map f := x.restrictedMap q f.le
  map_id c := by ext s; exact x.gcMap_id _ _
  map_comp f g := by
    ext s
    exact (x.gcMap_comp _ _ (Aster.canSwitch_same rfl f.le) (Aster.canSwitch_same rfl g.le)
      (Aster.canSwitch_same rfl (f ≫ g).le)).symm

def restrictedIso : (x.restrictedDiagram q).flip ⋙ colim ≅ (restrict q.ok).obj x.g :=
  boundsIso (S := (x.restrictedDiagram q).flip) (x.restrictedIn q)
    (fun s _ _ f => x.gcIn_w (q.play s) f.le) (fun s => x.gColimit (q.play s))

lemma spot_g_tests : StarTests X ((restrict q.ok).obj x.g) :=
  let t : StarTests X (x.restrictedDiagram q).flip :=
    .of_pointwise fun c => x.restricted_tests q c
  (t.post colim).iso (x.restrictedIso q)

lemma g_tests_impl : StarTests X x.g :=
  .of_fixed fun i => x.spot_g_tests (p.fixed i)

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
