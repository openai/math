module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Lens.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Raster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
import Mathlib.CategoryTheory.Filtered.Final

/-! # Running local series on precision germs

`reader` is the functor for precision-independent series; it reaches
the action of precision-dependent series, killing tiny families.
The action on any concentric jet where the clarity estimate holds
(hence, in particular, cofinally) is the jet multiplication.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv

open _root_.CategoryTheory CategoryTheory Limits BSD.P3 Vol Germ Precision Filter Topology

variable {D : Disk} {P Q : Idx}

namespace Read

/-- Zoom in along a cofinal concentric sequence. -/
def zoom (D : Disk) : Filter (Charts D) :=
  map (Charts.exists_cofinal D).choose atTop

instance : (zoom D).NeBot := by unfold zoom; infer_instance

theorem center : ∀ᶠ P in zoom D, P.val.disk.c = D.c :=
  eventually_map.mpr (Eventually.of_forall (Charts.exists_cofinal D).choose_spec.1)

theorem radius : Tendsto (fun P => P.val.disk.r) (zoom D) (𝓝 D.r) :=
  tendsto_map'_iff.mpr (Charts.exists_cofinal D).choose_spec.2.1

theorem steps (P : Charts D) : ∀ᶠ Q in zoom D, P.val.Steps Q.val :=
  eventually_map.mpr ((Charts.exists_cofinal D).choose_spec.2.2 P P.property)

private theorem extend {C : Type*} [Category* C] [HasColimitsOfSize.{0,0} C] {X : C}
    (F : Idx ⥤ C) (p : ObjectProperty (Charts D)) (hp : ∀ᶠ P in zoom D, p P)
    (f : ∀ P : Charts D, p P → (F.obj P ⟶ X))
    (h : ∀ P Q a b (s : P.val.Steps Q.val), F.map (homOfLE s.le) ≫ f Q b = f P a) :
    ∃ g : (Germs D).obj F ⟶ X, ∀ P a, Germs.ι P.property F ≫ g = f P a := by
  have : p.ι.Final := p.ι.final_of_exists_of_isFiltered_of_fullyFaithful fun P =>
    let ⟨Q,a,s⟩ := (hp.and (steps P)).exists; ⟨⟨Q,a⟩,⟨homOfLE s.le⟩⟩
  have w (P Q : Charts D) (a b) (s : P.val ⟶ Q.val) : F.map s ≫ f Q b = f P a := by
    rcases Idx.le_iff.mp s.le with e | k
    · obtain rfl := Subtype.ext e
      rw [show s = 𝟙 _ from rfl]; simp
    · exact h P Q a b k
  let c : Cocone (p.ι ⋙ Charts.incl D ⋙ F) := ⟨X, {
    app P := f P.obj P.property
    naturality P Q s := (w P.obj Q.obj _ _ ((Charts.incl D).map (p.ι.map s))).trans
      (Category.comp_id _).symm }⟩
  let hc := (Functor.Final.isColimitWhiskerEquiv p.ι _).symm (Germs.isColimit D F)
  exact ⟨hc.desc c, fun P a => hc.fac c ⟨P,a⟩⟩

variable {S : Probe} [S.Saturated] (i : Index)

theorem clear {X Y : Ban ℂ S} {f : ℕ → Series X Y} {w} (h : LWeight D.r size w f) :
    ∀ᶠ P in zoom D, Lens.Clear P.val w f := by
  obtain ⟨R,hR,h⟩ := h.thicken
  filter_upwards [radius.eventually (ge_mem_nhds (max_lt_iff.mp hR).1)] with P hP
  exact Lens.clear _ (h.restrict hP)

variable {i} in
theorem ext {X : Entire (Ban ℂ S)} {B} {f g : (O i D).obj X ⟶ B}
    (h : ∀ᶠ P in zoom D, (ι i P.property).app X ≫ f = (ι i P.property).app X ≫ g) :
    f = g := by
  apply Germ.hom_ext
  intro P hp
  obtain ⟨Q,s,e⟩ := ((steps ⟨P,hp⟩).and h).exists
  rw [← jumpJet_ι _ s.1 Q.property, NatTrans.comp_app, Category.assoc,e,Category.assoc]

variable {X Y Z : Raster (Ban ℂ S) D.r}

abbrev source (X : Raster (Ban ℂ S) D.r) := Entire.of X.base

abbrev A (P : Idx) (f : X ⟶ Y) := Lens.Clear P (fun _ => 0) f.series

def test (f : X ⟶ Y) (h : A P f) :
    (asJet i P).obj (source X) ⟶ (asJet i P).obj (source Y) :=
  asMap i (Lens.good h)

theorem test_jump (f : X ⟶ Y) (h : A P f) (k : A Q f)
    (c : P.disk.c = Q.disk.c) (s : P.Over Q.disk) :
    (jumpJet i s).app (source X) ≫ test i f k =
      test i f h ≫ (jumpJet i s).app (source Y) := by
  unfold test
  rw [jumpJet_app,jumpJet_app,← asMap_comp,← asMap_comp]
  exact asMap_eq (Lens.tiny_gap h c s)

abbrev ob (X : Raster (Ban ℂ S) D.r) := (O i D).obj (source X)

theorem exists_action (f : X ⟶ Y) :
    ∃ g : ob i X ⟶ ob i Y,
      ∀ (P : Charts D) (h : P.val.disk.c = D.c ∧ A P f),
        (ι i P.property).app (source X) ≫ g =
          test i f h.2 ≫ (ι i P.property).app (source Y) := by
  refine extend ((diagram i).obj (source X))
    (fun P => P.val.disk.c = D.c ∧ A P f) (center.and (clear f.weight))
    (fun P h => test i f h.2 ≫ (ι i P.property).app (source Y)) ?_
  intro P Q a b s
  erw [diagram_obj_map _ _ s, ← Category.assoc,
    test_jump i f a.2 b.2 (a.1.trans b.1.symm) s.1, Category.assoc,
    ← NatTrans.comp_app,jumpJet_ι]

def act (f : X ⟶ Y) : ob i X ⟶ ob i Y := (exists_action i f).choose

@[reassoc]
theorem ι_act (f : X ⟶ Y) (hp : P.Over D) (c : P.disk.c = D.c) (h : A P f) :
    (ι i hp).app _ ≫ act i f = test i f h ≫ (ι i hp).app _ :=
  (exists_action i f).choose_spec ⟨P,hp⟩ ⟨c,h⟩

theorem always (f : X ⟶ Y) : ∀ᶠ P in zoom D, A P.val f := clear f.weight

theorem act_id : act i (𝟙 X) = 𝟙 _ := by
  apply ext
  filter_upwards [center, always (𝟙 X)] with P c h
  have e : test i _ h = 𝟙 _ := by
    unfold test
    erw [← asMap_id]
    exact asMap_congr fun _ => by
      rw [Lens.on,Raster.id_series,scale_id]
      exact (Jensen.jet _).map_id _
  rw [ι_act _ _ _ c h,e,Category.id_comp,Category.comp_id]

theorem act_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    act i (f ≫ g) = act i f ≫ act i g := by
  apply ext
  filter_upwards [center,always f,always g,always (f ≫ g)] with P c a b h
  have e : test i _ h = test i _ a ≫ test i _ b := by
    unfold test
    rw [← asMap_comp]
    exact asMap_congr fun _ => by simp [Lens.on,scale_comp]
  rw [ι_act _ _ _ c h,ι_act_assoc _ _ _ c a,ι_act _ _ _ c b,e,Category.assoc]

theorem act_add (f g : X ⟶ Y) :
    act i (f+g) = act i f + act i g := by
  apply ext
  filter_upwards [center,always f,always g,always (f+g)] with P c a b h
  have e : test i _ h = test i _ a + test i _ b := by
    unfold test
    rw [← asMap_add]
    exact asMap_congr fun _ => by simp [Lens.on,scale_add]
  rw [Preadditive.comp_add,ι_act _ _ _ c h,ι_act _ _ _ c a,ι_act _ _ _ c b,
    e,Preadditive.add_comp]

theorem act_tiny (f : X ⟶ Y) (h : Raster.tiny f) : act i f = 0 := by
  apply ext
  filter_upwards [center,always f,clear h] with P c a b
  have e : test i _ a = 0 := asMap_eq_zero (Lens.tiny b)
  rw [ι_act _ _ _ c a,e,zero_comp,comp_zero]

variable {E : Disk}

def shrink (f : X ⟶ Y) (h : E ≤ D) :
    Raster.of (r := E.r) X.base ⟶ Raster.of Y.base :=
  ⟨_,f.weight.restrict
    ((le_add_of_nonneg_left dist_nonneg).trans (Disk.le_iff.mp h))⟩

/-- Compatibility with concentric restriction (including to points). -/
theorem act_shrink (f : X ⟶ Y) (h : E ≤ D) (hc : D.c = E.c) :
    act i f ≫ (res i h).app (source Y) =
      (res i h).app (source X) ≫
        (@act E S _ i (Raster.of X.base) (Raster.of Y.base) (shrink f h)) := by
  apply ext
  filter_upwards [center, always f] with P c a
  rw [ι_act_assoc _ _ _ c a, ← NatTrans.comp_app, ι_res, ← Category.assoc ((ι i _).app _),
    ← NatTrans.comp_app, ι_res, ι_act _ (shrink f h) _ (c.trans hc) a]
  rfl

end Read

variable {S : Probe} [S.Saturated]

/-- Action on germs. -/
@[instance_reducible]
def scanner (i : Index) (D : Disk) : Raster (Ban ℂ S) D.r ⥤ (i.site S).RAb where
  obj := Read.ob i
  map := Read.act i
  map_id _ := Read.act_id i
  map_comp := Read.act_comp i

instance (i : Index) : (scanner (S := S) i D).Additive where
  map_add := Read.act_add ..

abbrev reader (i : Index) (D : Disk) : LSeries (Ban ℂ S) D.r ⥤ (i.site S).RAb :=
  lock _ _ ⋙ scanner i D

theorem reach_reader (i : Index) (D : Disk) : Reach (reader (S := S) i D) :=
  ⟨scanner i D,inferInstance,fun _ _ f h => Read.act_tiny i f h,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv
