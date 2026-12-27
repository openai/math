module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Warp.Flight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Warp.External
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.Raise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Omission
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.TermSES


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Tide.Warp

open SharedCat Canvas Rect Motion

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

variable {B : Basin} {A : B.toContext.AxisRegion} {I : Type} [Fintype I]
  {p : Site} {M : Type} (x : Warp B A I) (w : Swatch p M)
  {D : Type*} [Category.{1} D] [Abelian D]
  (F : MatP A.ring ⥤ D) [F.Additive]
  [Finite M]

abbrev paint (j) := (x.port w j).apply F

section
variable [fl : Flooring p.cfg]

abbrev sketch (j) := (x.paint w F j).sketch

abbrev batch (j) (c : Finset ℝ) :=
  (tack x.depth).obj ((x.sketch w F j).chain c)

lemma omit_iso (j) {J K : Finset ℝ} (l : K ⊆ J) (h : (J : Set ℝ) ⊆ A.axes)
    (size : x.depth < K.card) :
    IsIso ((tack x.depth).map ((x.sketch w F j).shrink (Finset.coe_subset.mpr l))) := by
  have s := Sharp.panel_posts B w (x.std j) (x.fits j) F
  rw [tack_iso]
  exact fun i hi => (s.v.short (x.sketch w F j) l h i (hi.trans size.le)).2 (hi.trans_lt size)

variable {x w}

namespace External
variable (e : x.External w)

abbrev joint := x.b ∪ e.C

omit [Finite M] fl in
lemma sub : (e.joint : Set ℝ) ⊆ A.axes := by
  rw [joint, Finset.coe_union]
  exact Set.union_subset x.sub e.incl

lemma left (j) :
    IsIso ((tack x.depth).map ((x.sketch w F j).shrink
      (Finset.coe_subset.mpr (show x.b ⊆ e.joint from Finset.subset_union_left)))) :=
  x.omit_iso w F j Finset.subset_union_left e.sub
    (by rw [depth, b, Finset.card_map, Finset.card_univ]; omega)

lemma right (j) :
    IsIso ((tack x.depth).map ((x.sketch w F j).shrink
      (Finset.coe_subset.mpr (show e.C ⊆ e.joint from Finset.subset_union_right)))) :=
  x.omit_iso w F j Finset.subset_union_right e.sub
    (by have := e.large; unfold depth; omega)

def changeSide (j) : x.Z w F j ≅ x.batch w F j e.C :=
  let l := @asIso _ _ _ _ _ (e.left F j)
  let r := @asIso _ _ _ _ _ (e.right F j)
  l.symm ≪≫ r

omit [Finite M] fl in
lemma ample (i : ℤ) (hi : i ≤ x.depth) : Large e.C i :=
  large_finset _ (by have := e.large; unfold depth at hi; omega)

abbrev sp (a) := e.X.apply (e.tensor.obj a ⋙ F)

theorem spView (j) :
    Nonempty ((tack x.depth).obj (e.sp F (e.lamp j)).chain ≅ x.batch w F j e.C) := by
  let t := x.fitsSub j e.incl
  obtain ⟨f,g⟩ := (w.palette B).onto (x.std j) (x.fits j) t e.incl
  let X := (x.paint w F j).restrict e.incl
  let Y := ((w.palette B).panel (x.std j) t).apply F
  let p := X.iso_map Y (f.post F) (g.post F)
  let r : (e.sp F (e.lamp j)).ink ≅ Y.ink := (View.postFunctor F).mapIso (e.iso j)
  let q := (e.sp F (e.lamp j)).iso_map Y r.hom (Canvas.Clear.of_isIso _ _)
  let a := @asIso _ _ _ _ _ p
  let b := @asIso _ _ _ _ _ q
  exact ⟨(tack _).mapIso (b ≪≫ a.symm)⟩

end External

end

section

variable {f g : Flooring p.cfg} (h : f ≤ g)

abbrev climb (j) (c : Finset ℝ) :
    x.batch w F (fl := f) j c ⟶ x.batch w F (fl := g) j c :=
  (tack x.depth).map ((x.paint w F j).raiseAt h c)

lemma climb_iso_iff (j) {a b : Finset ℝ} (l : a ⊆ b)
    (H : ∀ r, IsIso ((tack x.depth).map
      ((x.sketch w F (fl := r) j).shrink (Finset.coe_subset.mpr l)))) :
    IsIso (x.climb w F h j a) ↔ IsIso (x.climb w F h j b) := by
  let ρ (r : Flooring p.cfg) := (tack x.depth).map
      ((x.sketch w F (fl := r) j).shrink (Finset.coe_subset.mpr l))
  have : ∀ r, IsIso (ρ r) := H
  have E : ρ f ≫ x.climb w F h j a = x.climb w F h j b ≫ ρ g := by
    unfold ρ climb
    rw [← Functor.map_comp, ← Functor.map_comp]
    let X := x.sketch w F (fl := f) j
    let u := (x.paint w F j).raise h
    exact congrArg (tack x.depth).map
      ((X.shrink_chain u (Finset.coe_subset.mpr l) (Set.Subset.refl _)).trans
        (X.chain_shrink u (Set.Subset.refl _) (Finset.coe_subset.mpr l)).symm)
  rw [← isIso_comp_left_iff (ρ f) (x.climb w F h j a), E, isIso_comp_right_iff]

variable {x w}

lemma External.climb_spare (e : x.External w) (j) :
    IsIso (x.climb w F h j e.C) :=
  (tack_iso _).mpr (fun i hi =>
    (x.paint w F j).raiseAt_quasi h e.incl i (e.ample i hi))

variable (x w) [LinearOrder I]

theorem placement_raise (s : A.Separate) (j) : IsIso (x.climb w F h j x.b) := by
  obtain ⟨e⟩ := x.external w s
  exact (x.climb_iso_iff w F h j (show x.b ⊆ e.joint from Finset.subset_union_left)
    (fun r => e.left (fl := r) F j)).mpr ((x.climb_iso_iff w F h j Finset.subset_union_right
      (fun r => e.right (fl := r) F j)).mp (e.climb_spare F h j))

end

variable {x w}

local notation "U" => universal A

omit [Finite M] in
lemma nom_port : x.port w x.nom = (x.door w).panel := by
  unfold port
  suffices ∀ (h : (x.D x.nom).Standard) (g : Fits (x.D x.nom) A A.axes),
      (w.palette B).panel h g = (x.door w).panel from this _ _
  rw [x.nom_eq]
  intros
  rfl

section
open scoped BottomWeight

lemma reference_full :
    Nonempty ((tack x.depth).obj (x.paint w U x.nom).chain ≅ moor.obj (x.home w U)) := by
  unfold paint
  rw [nom_port]
  let a := (x.key w).sigla
  have := a.quasi
  let i := @asIso _ _ _ _ _ ((tack_iso (n := x.depth) a.sign).mpr (fun _ _ =>
    inferInstance))
  exact ⟨i ≪≫ (haulTack PIP.const _ _).symm⟩

lemma External.reference_bottom (e : x.External w) :
    Nonempty (x.batch w U x.nom e.C ≅ moor.obj (x.home w U)) := by
  let X := x.paint w U x.nom
  let f := X.map (X.restrict e.incl) (𝟙 X.ink) e.incl
  let i := @asIso _ _ _ _ _ ((tack_iso (n := x.depth) f).mpr (fun j h =>
    X.quasi_restrict _ _ (e.ample j h)))
  exact ⟨i.symm ≪≫ reference_full.some⟩

end

variable [fl : Flooring p.cfg]

lemma External.reference (e : x.External w) :
    Nonempty (x.batch w U x.nom e.C ≅ moor.obj (x.home w U)) := by
  let b := p.cfg.bottomWeight
  let g : Flooring p.cfg := .constant (max fl.cap b.cap)
  have h : fl ≤ g := fun i => (fl.bound i).trans (le_max_left _ _)
  have k : b ≤ g := fun i => (b.bound i).trans (le_max_right _ _)
  exact ⟨@asIso _ _ _ _ _ (e.climb_spare U h x.nom) ≪≫
    (@asIso _ _ _ _ _ (e.climb_spare U k x.nom)).symm ≪≫ e.reference_bottom.some⟩

omit fl in
lemma home_band :
    Band x.depth (x.home w F) := by
  let K : CochainComplex D ℤ := (F.mapHomologicalComplex _).obj (x.matrix w)
  have : K.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff ..).mpr
    (fun i hi => F.map_isZero ((MatP.free _).map_isZero ((x.key w).below i hi)))
  exact tack_band K (by infer_instance) _

namespace External

variable (e : x.External w)

def arrow {a b} (f : a ⟶ b) : (e.sp F a).ink ⟶ (e.sp F b).ink :=
  e.X.ink.whisker (Functor.whiskerRight (e.tensor.map f) F)

def convoy : MatP e.S ⥤ CochainComplex (PIP D) ℤ where
  obj a := (e.sp F a).chain
  map f := Paint.map (e.sp F _) (e.sp F _) (e.arrow F f) (Set.Subset.refl _)
  map_id a := by
    have : e.arrow F (𝟙 a) = 𝟙 (e.sp F a).ink := by
      unfold arrow
      erw [e.tensor.map_id, Functor.whiskerRight_id]
      rfl
    rw [this]
    exact Paint.map_id _
  map_comp f g := by
    symm
    apply Paint.map_comp
    intro i
    unfold arrow
    rw [e.tensor.map_comp, Functor.whiskerRight_comp]
    rfl

open Category

-- Preservation of SES for biproducts implies additivity. In the test
-- for f + g, subtract off the f contribution: by exactness the
-- remaining map vanishes on the first summand and so is determined
-- by the restriction to the second.
private lemma additive
    {C E : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    [Category* E] [Abelian E] (G : C ⥤ E)
    (h : ∀ a b, IsSES (G.map (biprod.inl : a ⟶ a ⊞ b)) (G.map biprod.snd)) :
    G.Additive where
  map_add {a b} f g := by
    have z : G.map (0 : a ⟶ a) = 0 := by
      have := (h a a).zero
      rwa [← G.map_comp, biprod.inl_snd] at this
    let u := biprod.lift (𝟙 a) (𝟙 a)
    let v := G.map (biprod.desc f g) - G.map (biprod.fst : a ⊞ a ⟶ a) ≫ G.map f
    have p : G.map biprod.inl ≫ v = 0 := by
      rw [show v = _ - _ from rfl, Preadditive.comp_sub, ← G.map_comp, biprod.inl_desc,
        ← G.map_comp_assoc, biprod.inl_fst, G.map_id, id_comp, sub_self]
    have w : G.map biprod.inr ≫ v = G.map g := by
      rw [show v = _ - _ from rfl, Preadditive.comp_sub, ← G.map_comp, biprod.inr_desc,
        ← G.map_comp_assoc, biprod.inr_fst, z, zero_comp, sub_zero]
    have t := (h a a).g_desc v p
    have e : G.map u ≫ v = G.map g := by
      rw [← w, ← t, ← G.map_comp_assoc, ← G.map_comp_assoc, biprod.inr_snd]
      rw [show u = biprod.lift _ _ from rfl, biprod.lift_snd]
    unfold v u at e
    rw [Preadditive.comp_sub, ← G.map_comp, biprod.lift_desc, id_comp, id_comp,
      ← G.map_comp_assoc, biprod.lift_fst, G.map_id, id_comp] at e
    exact (sub_eq_iff_eq_add'.mp e)

instance : (e.convoy F).Additive := by
  refine additive _ fun a b => Paint.map_ses (e.sp F _) (e.sp F _) (e.sp F _)
    (e.arrow F _) (e.arrow F _) (fun i => ?_)
  let s : Wide.Splitting (biprod.inl : a ⟶ a ⊞ b) biprod.snd :=
    ⟨biprod.fst, biprod.inr, biprod.inl_snd, biprod.inl_fst, biprod.inr_snd, biprod.total⟩
  let G := e.tensor ⋙ (evaluation _ _).obj (e.X.ink.obj i) ⋙ F
  exact (s.map G).ses.isSES

/-- As additive functor the descended one evaluates the spectator calculation
in the tower. -/
theorem carry : ∃ m : x.Flight w U e,
    Nonempty (m.functor ⋙ moor ≅ e.convoy U ⋙ tack x.depth) := by
  obtain ⟨N,hN,b,⟨i⟩⟩ := descend StdD.pipFF (e.convoy U ⋙ tack x.depth) x.depth (by
    intro a
    let X := e.sp U a
    have : X.chain.IsStrictlyGE 0 :=
      (CochainComplex.isStrictlyGE_iff ..).mpr (X.sketch.marked e.C).neg
    exact tack_band X.chain (by infer_instance) _) (by
    intro a i hi
    let X := e.sp U a
    exact (X.constant i (e.ample i hi)).ofIso (heartTack X.chain hi).symm)
  let seat j : moor.obj (N.obj (e.lamp j)) ≅ x.batch w U j e.C :=
    i.app _ ≪≫ (e.spView U j).some
  obtain ⟨j⟩ := haul_iso StdD.pipFF (b _) (home_band U (x := x) (w := w))
    (seat x.nom ≪≫ e.reference.some)
  exact ⟨{
    functor := N
    band := b
    see k := seat k ≪≫ (e.changeSide U k).symm
    base := N.mapIso e.unit.symm ≪≫ j
  }, ⟨i⟩⟩

end External

variable (x w) [LinearOrder I]

theorem placement (h : A.Separate) : ∃ e, Nonempty (x.Flight w F e) := by
  obtain ⟨e⟩ := x.external w h
  obtain ⟨m, -⟩ := e.carry
  exact ⟨e, ⟨m.eval F⟩⟩

end BSD.P4.Tide.Warp

end OAI.NumberTheory.BirchSwinnertonDyer
