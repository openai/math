module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.ReadG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StarBoundsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Section.FixedLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact

/-!
# Formal plate readings are epic

Small plates follow from thick readings and epicity of the star projections.
For the two halves of a cut we know both projections epic by induction.
We separate them using a cutoff on fixed-root sections. At the root of the
cut one can truncate the formal section to the cut depth (after an epi),
with control on its readings there. Via checking on all small subplates
this controls the plate readings: we retained the left one and killed the
right one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits P3.Stars SharedCat

attribute [local instance_reducible] IP.const PIP.const

universe v

namespace Valid

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
  {X : Raw p C} (x : Valid X) {F : Finset ℝ} {i : ℝ}

abbrev opt (s : p.Plays) (hs : F ⊆ s.val.face) (I) :=
  x.beamer.formalSee x.G s hs I

abbrev pl (A : Plate) (h : F ⊆ A.face) :=
  x.beamer.plate x.G A h

def optMap (q : Spot p) (I) :
    (restrict q.ok).obj x.g ⟶ x.sight.slice q I ⋙ IP.const where
  app s := x.gSee (q.play s) I
  naturality _ _ f := (x.beamer.turn ((q.elem f).pass le_rfl)).symm

def optMapFrom (q : Spot p) (d) (I) :
    x.restricted q d ⟶ x.sight.slice q I ⋙ IP.const :=
  x.restrictedIn q d ≫ x.optMap q I

lemma optMapFrom_app (q : Spot p) d I s :
    (x.optMapFrom q d I).app s = x.gcSee (q.play s) d I :=
  x.gcIn_see ..

def optSection (F) (q : Spot p) (I) :
    Section (x.sight.slice q I ⋙ IP.const ⋙ Pro.const)
      (fun s => s.val.face = F) (x.G.diagram.obj F) where
  proj s e := x.opt (q.play s) e.ge I
  w {_ _} f e _ := (x.beamer.beam x.G F).turn ((q.elem f).pass le_rfl) e.ge

lemma section_lift (hi : i ∈ F) {D : PIP C} {W : (p.fixed i).Stars ⥤ PIP C}
    (Y : Section W (fun s => s.val.face = F) D)
    (f : W ⟶ atRoot (x.g ⋙ Pro.const) i) :
    ∃ y : D ⟶ x.G.diagram.obj F,
      ∀ s : (p.fixed i).Stars, ∀ e : s.val.face = F,
        y ≫ x.G.proj ((p.fixed i).play s) e.ge = Y.proj s e ≫ f.app s := by
  let S : Section (x.g ⋙ Pro.const) (fun s => s.val.face = F ∧ s.val.root = i) D := {
    proj := fun s h =>
      let s' : (p.fixed i).Stars := ⟨_, s.property, h.2⟩
      Y.proj s' h.1 ≫ f.app s'
    w := by
      intro s t k a b
      let s' : (p.fixed i).Stars := ⟨_, s.property, a.2⟩
      let t' : (p.fixed i).Stars := ⟨_, t.property, b.2⟩
      change (Y.proj s' a.1 ≫ f.app s') ≫
        (atRoot _ i).map (homOfLE k.le : s' ⟶ t') = Y.proj t' b.1 ≫ f.app t'
      rw [Category.assoc, ← f.naturality, Y.w_assoc _ _ b.1]
  }
  obtain ⟨y,h⟩ := (x.G.fixed p.stage.domain
    (x.g_tests.post Pro.const).toSubdivision F i hi).liftExists S
  exact ⟨y, fun s e => h ((p.fixed i).play s) ⟨e,s.property.2⟩⟩

lemma trim_opt (hi : i ∈ F) (I : Slab) (h : I.lo ≤ I.hi) :
    ∃ (D : PIP C) (e y : D ⟶ x.G.diagram.obj F), Epi e ∧
      ∀ s : p.Plays, ∀ k : s.val.face = F, s.val.root = i →
        y ≫ x.opt s k.ge I = e ≫ x.opt s k.ge I ∧
        ∀ J : Slab, I.hi ≤ J.lo → y ≫ x.opt s k.ge J = 0 := by
  let q := p.fixed i
  have t (d) := (x.restricted_tests q d).post Pro.const
  obtain ⟨D,e,Y,ep,lift⟩ :=
    (x.optSection F q I).lift_fixed p.stage.domain
      (t I.lo).toSubdivision (t I.hi).toSubdivision
      ((x.slice_tests q I).post _).toSubdivision (t I.lo).shrink
      (Functor.whiskerRight (x.restrictedMap q h) Pro.const)
      (Functor.whiskerRight (x.optMapFrom q I.hi I) Pro.const)
      (fun s _ => IsSES.map (by
        rw [optMapFrom_app]
        exact x.gcSee_ses _ h) Pro.const)
  obtain ⟨y,r⟩ := x.section_lift hi Y
    (Functor.whiskerRight (x.restrictedIn q I.hi) Pro.const)
  refine ⟨D,e,y,ep,?_⟩
  intro s k hroot
  let u : q.Stars := ⟨_, s.property, hroot⟩
  have form (J) : y ≫ x.opt s k.ge J =
      Y.proj u k ≫ Pro.const.map ((x.optMapFrom q I.hi J).app u) := by
    erw [opt, Beamer.formalSee, ← Category.assoc, r u k, Category.assoc]
    rw [optMapFrom, NatTrans.comp_app, Pro.const.map_comp]
    rfl
  refine ⟨(form I).trans (lift u k), fun J d => ?_⟩
  erw [form, optMapFrom_app, x.gcSee_low _ J d, Functor.map_zero, comp_zero]


lemma pl_eq (A : Plate) (hi : i ∈ A.face) (I : Slab) (w : I ≤ A.slab i)
    {D : PIP C} (y z : D ⟶ x.G.diagram.obj A.face)
    (h : ∀ s : p.Plays, ∀ k : s.val.face = A.face, s.val.root = i →
      y ≫ x.opt s k.ge I = z ≫ x.opt s k.ge I) :
    y ≫ x.pl A le_rfl = z ≫ x.pl A le_rfl := by
  refine (x.sight.post PIP.const).joint (.small A zero_lt_one) ?_
  intro B ab e _ small
  obtain ⟨s,r,t⟩ := small.exists_thick_root (p := p) (by linarith [p.bound]) (ab.1 hi)
  have k := t.face.trans e.symm
  have J : I ≤ B.slab s.val.root := r.symm ▸ w.trans (ab.2 i hi)
  have fac : x.opt s k.ge I ≫
      PIP.const.map (X.sight.proj s J) ≫ PIP.const.map (X.sight.showCell t)
      = x.pl A le_rfl ≫ PIP.const.map (X.sight.act ab) := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) ((x.beamer.beam x.G _).turn (.self s J) k.ge)).trans
      ((x.beamer.formalSee_show x.G t k.ge).trans (x.beamer.plate_act _ ab le_rfl).symm)
  rw [Category.assoc, Category.assoc, View.post_act, ← fac,
    ← Category.assoc, h s k r, Category.assoc]

lemma trim_cut (A : Plate) (hi : i ∈ A.face) (d) :
    ∃ (D : PIP C) (e y : D ⟶ x.G.diagram.obj A.face),
      Epi e ∧ y ≫ x.pl (A.left i d) le_rfl = e ≫ x.pl (A.left i d) le_rfl ∧
      y ≫ x.pl (A.right i d) le_rfl = 0 := by
  let I : Slab := ⟨min (A.slab i).lo d, d⟩
  have left : I ≤ (A.left i d).slab i := by
    rw [Plate.left, Plate.replace_slab_same]
    exact ⟨min_le_left .., min_le_right ..⟩
  have right : I.hi ≤ ((A.right i d).slab i).lo := by
    rw [Plate.right, Plate.replace_slab_same]
    exact le_max_right ..
  obtain ⟨D,e,y,epi,h⟩ := x.trim_opt hi I (min_le_right ..)
  exact ⟨D,e,y,epi,
    x.pl_eq (A.left i d) hi I left y e (fun s k r => (h s k r).1),
    (x.pl_eq (A.right i d) hi _ le_rfl y 0
      (fun s k r => ((h s k r).2 _ right).trans (zero_comp ..).symm)).trans (zero_comp ..)⟩

lemma pl_epi_small (A : Plate) (small : A.Small 1) : Epi (x.pl A le_rfl) := by
  obtain ⟨s,t⟩ := small.exists_thick p
  have := x.G.epi_proj (x.g_tests.post Pro.const).regular A.face s t.face
  have : Epi (x.beamer.see s (A.slab s.val.root)) := x.gSee_epi ..
  have := x.sight.epi_showCell t
  rw [pl, ← x.beamer.formalSee_show x.G t t.face.ge, Beamer.formalSee]
  infer_instance

end Valid

lemma Bisect.epi_of_separate
    {C : Type*} [Category* C] [Abelian C]
    {A L R G D : C} {l : A ⟶ L} {r : A ⟶ R} (b : Bisect l r)
    (g : G ⟶ A) {p : G ⟶ L} {q : G ⟶ R}
    (hp : Epi p) (hq : Epi q)
    (wl : g ≫ l = p) (wr : g ≫ r = q)
    {e y : D ⟶ G} (he : Epi e) (yl : y ≫ p = e ≫ p) (yr : y ≫ q = 0) :
    Epi g := by
  rw [Preadditive.epi_iff_cancel_zero]
  obtain ⟨i,il,ir⟩ := b.pair (𝟙 L) 0
  obtain ⟨j,jl,jr⟩ := b.pair 0 (𝟙 R)
  have sum : l ≫ i + r ≫ j = 𝟙 A := b.joint (by simp [il, jl]) (by simp [ir, jr])
  intro Z f z
  have left : i ≫ f = 0 := by
    have w : (e ≫ p) ≫ i = y ≫ g :=
      b.joint (by simp [il, wl, yl]) (by simp [ir, wr, yr])
    rw [← cancel_epi (e ≫ p), ← Category.assoc, w, Category.assoc, z, comp_zero, comp_zero]
  have eq : f = r ≫ j ≫ f := by
    simpa [left] using (congrArg (· ≫ f) sum).symm
  have right : j ≫ f = 0 := by
    rw [eq, ← Category.assoc, wr] at z
    rw [← cancel_epi q, z, comp_zero]
  rw [eq, right, comp_zero]

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
  {X : Raw p C} (x : Valid X)

lemma Valid.plate_epi_impl (A : Plate) :
    Epi (x.beamer.plate x.G A le_rfl) := by
  let S := x.sight.post PIP.const
  induction Plate.Tiled.small A zero_lt_one with
  | dead h => exact (S.cell_empty _ h).epi _
  | leaf h => exact x.pl_epi_small _ h
  | @cut A i hi d _ _ l r =>
    obtain ⟨_,_,_,ep,u,v⟩ := x.trim_cut A hi d
    exact (S.cell_split A i hi d).epi_of_separate _ l r
      (x.beamer.plate_act x.G (A.le_left i d) le_rfl)
      (x.beamer.plate_act x.G (A.le_right i d) le_rfl)
      ep u v

private lemma epi_into_limit
    {D : Type*} [Category* D] [Abelian D]
    {J : Type} [SmallCategory J] [CategoryTheory.IsConnected J]
    [HasLimitsOfShape J D] [HasExactLimitsOfShape J D]
    {F : J ⥤ D} {c : Cone F} (k : IsLimit c)
    {G : D} (f : G ⟶ c.pt) (h : ∀ j, Epi (f ≫ c.π.app j)) :
    Epi f := by
  let K := (Functor.const J).obj G
  let t : K ⟶ F := (Functor.const J).map f ≫ c.π
  have : ∀ j, Epi (t.app j) := h
  have := NatTrans.epi_of_epi_app t
  let p : lim.obj K ⟶ G := (isLimitConstCone J G).lift (limit.cone K)
  let e : lim.obj F ≅ c.pt := (limit.isLimit F).conePointUniqueUpToIso k
  refine epi_of_epi_fac (show p ≫ f = lim.map t ≫ e.hom from k.hom_ext fun j => ?_)
  have u : e.hom ≫ c.π.app j = limit.π F j := k.fac _ _
  have v : p = limit.π K j :=
    (Category.comp_id p).symm.trans ((isLimitConstCone J G).fac (limit.cone K) j)
  erw [Category.assoc, Category.assoc, u, v, limMap_π]
  rfl

attribute [local instance] IsCofiltered.isConnected

lemma Valid.GA_epi_impl [fl : Flooring p] (F) : Epi (x.GR.app F ≫ x.RA.app F) := by
  rcases F.eq_empty_or_nonempty with rfl | h
  · exact x.A_empty.epi _
  refine epi_into_limit (x.paneLimit h) _ fun b => ?_
  change Epi ((x.GR.app F ≫ x.RA.app F) ≫ x.pane h b.unop)
  rw [pane, Category.assoc, GR_cell]
  exact x.plate_epi_impl _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
