import Mathlib.CategoryTheory.Comma.LocallySmall
import OAI.CategoryTheory.DG.EquivariantMarkings

/-!
The comma category of arrows into a functor relates two classes of solutions preserved by weak
equivalences.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor Limits
universe v u

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- Pairs with connecting map. -/
abbrev CommaTo (R : D ⥤ C) := Comma (𝟭 _) R

namespace CommaTo
variable (R : D ⥤ C)

abbrev snd := Comma.snd (𝟭 _) R

abbrev fst := Comma.fst (𝟭 _) R

section
variable {R} {X Y : CommaTo R}

/-- Construct an arrow. -/
abbrev homMk (l : X.left ⟶ Y.left) (r : X.right ⟶ Y.right)
    (e : l ≫ Y.hom = X.hom ≫ R.map r) : X ⟶ Y := ⟨l, r, e⟩

@[reassoc] lemma sq (f : X ⟶ Y) :
    f.left ≫ Y.hom = X.hom ≫ R.map f.right :=
  f.w

end

section Relative

variable [Relative C] [Relative D]

scoped instance relative : Relative (CommaTo R) where
  weakEq := (equivs C).inverseImage (fst R) ⊓ (equivs D).inverseImage (snd R)
  iso f := ⟨WeakEq.iso ((fst R).map f), WeakEq.iso ((snd R).map f)⟩

lemma homotopical_snd : Homotopical (snd R) :=
  fun _ _ _ h => h.2

end Relative

-- Free extensions for both projections.

section
variable {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)

def inl : C ⥤ CommaTo R where
  obj x := ⟨x, L.obj x, a.unit.app x⟩
  map f := homMk f (L.map f) (a.unit.naturality f)
  map_id _ := by ext; exacts [rfl, L.map_id _]
  map_comp _ _ := by ext; exacts [rfl, L.map_comp _ _]

def adjunct (X : CommaTo R) : L.obj X.left ⟶ X.right :=
  (a.homEquiv _ _).symm X.hom

lemma adjunct_left (X : CommaTo R) :
    a.unit.app X.left ≫ R.map (adjunct a X) = X.hom := by
  erw [← a.homEquiv_unit]; exact Equiv.apply_symm_apply ..

@[reassoc] lemma adjunct_nat {X Y : CommaTo R} (f : X ⟶ Y) :
    L.map f.left ≫ adjunct a Y = adjunct a X ≫ f.right := by
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right]
  unfold adjunct
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, sq]

def adjLeft : inl a ⊣ fst R where
  unit := 𝟙 _
  counit := {
    app := fun X => homMk (𝟙 _) (adjunct a X) (by rw [id_comp]; exact (adjunct_left a X).symm)
    naturality := fun _ _ f => by
      ext
      · exact (comp_id _).trans (id_comp _).symm
      · exact adjunct_nat a f }
  left_triangle_components x := by
    erw [NatTrans.id_app, (inl a).map_id, id_comp]
    ext
    · rfl
    · change (a.homEquiv _ _).symm (a.unit.app x) = 𝟙 _
      erw [Equiv.symm_apply_eq, a.homEquiv_unit, R.map_id, comp_id]
      rfl
  right_triangle_components _ := id_comp _

end

section
variable [HasInitial C]

def inr : D ⥤ CommaTo R where
  obj y := ⟨_, y, initial.to _⟩
  map f := homMk (𝟙 _) f (initial.hom_ext ..)
  map_id _ := rfl
  map_comp _ _ := by ext; exacts [initial.hom_ext .., rfl]

def adjRight : inr R ⊣ snd R where
  unit := 𝟙 _
  counit := {
    app := fun X => homMk (initial.to _) (𝟙 _) (initial.hom_ext ..)
    naturality := fun _ _ f => by
      ext
      · exact initial.hom_ext ..
      · exact (comp_id _).trans (id_comp _).symm }
  left_triangle_components _ := by
    ext
    · exact initial.hom_ext ..
    · exact id_comp _
  right_triangle_components _ := id_comp _

end

section Track

private def Side (C D : Type u) (b : Bool) :=
  match b with
  | false => C
  | true => D

local instance (b : Bool) : Category.{v} (Side C D b) :=
  match b with
  | false => inferInstanceAs (Category C)
  | true => inferInstanceAs (Category D)

local instance [Relative C] [Relative D] (b : Bool) : Relative (Side C D b) :=
  match b with
  | false => inferInstanceAs (Relative C)
  | true => inferInstanceAs (Relative D)

private def projectAt (b) : CommaTo R ⥤ Side C D b :=
  match b with
  | false => fst R
  | true => snd R

variable [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]

local instance (b : Bool) : HasColimitsOfSize.{0,0} (Side C D b) :=
  match b with
  | false => inferInstanceAs (HasColimitsOfSize.{0,0} C)
  | true => inferInstanceAs (HasColimitsOfSize.{0,0} D)

local instance (b) : PreservesColimitsOfSize.{0,0} (projectAt R b) :=
  ⟨fun {J} _ => match b with
    | false => inferInstanceAs (PreservesColimitsOfShape J (fst R))
    | true => inferInstanceAs (PreservesColimitsOfShape J (snd R))⟩

variable {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)

private def leftAdjointAt (b) : Side C D b ⥤ CommaTo R :=
  match b with
  | false => inl a
  | true => inr R

private def adjunctionFamily : AdjunctionFamily (CommaTo R) (Side C D) where
  R := projectAt R
  L := leftAdjointAt a
  adj b := match b with
    | false => adjLeft a
    | true => adjRight R

local instance (b) : PreservesColimitsOfShape ℕ ((adjunctionFamily a).R b) :=
  inferInstanceAs (PreservesColimitsOfShape ℕ (projectAt R b))

variable [HasCofFactorization C] [HasCofFactorization D]

local instance (b : Bool) : HasCofFactorization (Side C D b) :=
  match b with
  | false => inferInstanceAs (HasCofFactorization C)
  | true => inferInstanceAs (HasCofFactorization D)

@[implicit_reducible]
def factorization : HasCofFactorization (CommaTo R) :=
  (adjunctionFamily a).projective

lemma trivialFib_iff {X Y : CommaTo R} (f : X ⟶ Y) :
    letI := factorization a
    trivialFib (CommaTo R) f ↔ trivialFib C f.left ∧ trivialFib D f.right := by
  let := factorization a
  exact ⟨fun h => ⟨h false, h true⟩,
    fun h b => match b with
    | false => h.1
    | true => h.2⟩

open MorphismProperty

lemma cof_left :
    letI := factorization a
    cof (CommaTo R) ≤ (cof C).inverseImage (fst R) := by
  have sticky : PreservesConnectedColimits (fst R) := fun _ _ _ => inferInstance
  refine (adjunctionFamily a).generated ((cellular_llp _).pull sticky) ?_
  intro b
  cases b with
  | false => exact fun _ _ _ h => h
  | true => exact fun _ _ _ _ => (cof C).id_mem _

variable (h : trivialFib D ≤ (trivialFib C).inverseImage R)

include h in
lemma cof_right :
    letI := factorization a
    cof (CommaTo R) ≤ (cof D).inverseImage (snd R) := by
  have sticky : PreservesConnectedColimits (snd R) := fun _ _ _ => inferInstance
  refine (adjunctionFamily a).generated ((cellular_llp _).pull sticky) ?_
  intro b
  cases b with
  | true => exact fun _ _ _ k => k
  | false =>
    exact fun _ _ f k _ _ p g =>
      (a.hasLiftingProperty_iff f p).mpr (k _ (h p g))

variable [Relative C] [Relative D] [CofCategory C] [CofCategory D]

local instance (b : Bool) : CofCategory (Side C D b) :=
  match b with
  | false => inferInstanceAs (CofCategory C)
  | true => inferInstanceAs (CofCategory D)

include h in
lemma cofCategory : letI := factorization a; CofCategory (CommaTo R) := by
  let := factorization a
  refine cofCategory_detect (projectAt R) (fun _ _ _ _ => inferInstance) ?_ ?_ ?_
  · intro _ _ f
    exact ⟨fun w b => match b with
      | false => w.1
      | true => w.2,
      fun w => ⟨w false, w true⟩⟩
  · intro _ _ f k
    obtain ⟨l, r⟩ := (trivialFib_iff a _).mp k
    exact ⟨trivialFib_weakEq l, trivialFib_weakEq r⟩
  · rintro (_|_)
    · exact cof_left a
    · exact cof_right a h

end Track

variable {R} {t : InvolutionData C} {s : InvolutionData D} (u : s.Intertwiner t R)

def flip : CommaTo R ⥤ CommaTo R where
  obj X := ⟨t.R.obj X.left, s.R.obj X.right,
    t.R.map X.hom ≫ inv (u.app X.right)⟩
  map f := homMk (t.R.map f.left) (s.R.map f.right) (by
    dsimp
    rw [← cancel_mono (u.app _), assoc, assoc, IsIso.inv_hom_id, comp_id,
      assoc, u.natural, assoc, IsIso.inv_hom_id_assoc,
      ← t.R.map_comp, ← t.R.map_comp, sq])
  map_id X := by ext; exacts [t.R.map_id X.left,s.R.map_id X.right]
  map_comp f g := by ext; exacts [t.R.map_comp f.left g.left,s.R.map_comp f.right g.right]

def squareInvolution (X : CommaTo R) : X ⟶ (flip u).obj ((flip u).obj X) :=
  homMk (t.step _) (s.step _) (by
    dsimp [flip]
    erw [← cancel_mono (u.app _ ≫ t.R.map (u.app X.right)), assoc X.hom, u.law,
      assoc, assoc, IsIso.inv_hom_id_assoc, ← t.R.map_comp, assoc, IsIso.inv_hom_id,
      comp_id, ← t.natural])

def involution : InvolutionData (CommaTo R) where
  R := flip u
  step := squareInvolution u
  iso X := (Comma.isoMk (X := X) (Y := (flip u).obj ((flip u).obj X))
    (asIso (t.step X.left)) (asIso (s.step X.right)) (squareInvolution u X).w).isIso_hom
  natural f := by ext; exacts [t.natural f.left,s.natural f.right]
  map_step X := by ext; exacts [t.map_step X.left,s.map_step X.right]

lemma involution_homotopical [Relative C] [Relative D] (dt : Homotopical t.R)
    (ds : Homotopical s.R) :
    Homotopical (involution u).R :=
  fun _ _ _ w => ⟨dt w.1, ds w.2⟩

variable {u} {X Y : CommaTo R}

def fixedLeft (x : (involution u).Equivariant X) : t.Equivariant X.left where
  hom := x.hom.left
  law := congrArg CommaMorphism.left x.law

def fixedRight (x : (involution u).Equivariant X) : s.Equivariant X.right where
  hom := x.hom.right
  law := congrArg CommaMorphism.right x.law

lemma fixedKeeps (x : (involution u).Equivariant X) :
    (fixedLeft x).Intertwines (u.fixed (fixedRight x)) X.hom := by
  dsimp [InvolutionData.Equivariant.Intertwines, fixedLeft, fixedRight,
      InvolutionData.Intertwiner.fixed]
  rw [← assoc, ← sq]
  dsimp [involution, flip]
  erw [assoc, assoc, IsIso.inv_hom_id, comp_id]

end CommaTo

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.CommaTo

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor Limits MorphismProperty

universe v u
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  [Relative C] [Relative D]

structure Comparison (R : D ⥤ C) where
  homotopical : Homotopical R

  leftProperty : ObjectProperty C
  rightProperty : ObjectProperty D
  invariant_left : FullSubcat.WeakEqInvariant leftProperty
  invariant_right : FullSubcat.WeakEqInvariant rightProperty

  weak : MorphismProperty C
  weak_le : equivs C ≤ weak
  [weak_three : weak.HasTwoOutOfThreeProperty]
  /-- The linked functors. -/
  comparison : C ⥤ C
  resolution : C ⥤ C
  η : 𝟭 C ⟶ comparison
  μ : resolution ⟶ comparison
  weakEq_η {X} : leftProperty X → WeakEq (η.app X)
  weakEq_μ {X} : leftProperty X → WeakEq (μ.app X)
  resolves {X} : rightProperty X → leftProperty (resolution.obj (R.obj X))
  μ_R {X} : rightProperty X → weak (μ.app (R.obj X))
  η_R {X} : rightProperty X → WeakEq (η.app (R.obj X))
  resolution_inverts {X Y} {f : X ⟶ Y} : weak f → WeakEq (resolution.map f)

namespace Comparison

variable {R : D ⥤ C} (s : Comparison R)
attribute [instance] weak_three

structure Compatible (X : CommaTo R) : Prop where
  left : s.leftProperty X.left
  right : s.rightProperty X.right
  weak : s.weak X.hom

lemma weakEqInvariant : FullSubcat.WeakEqInvariant s.Compatible := by
  intro X Y f w
  have h : s.weak X.hom ↔ s.weak Y.hom := by
    erw [← s.weak.postcomp_iff (W' := s.weak) _ _ (s.weak_le _ (s.homotopical w.2)),
      ← sq f, s.weak.precomp_iff (W' := s.weak) _ _ (s.weak_le _ w.1)]
  exact ⟨fun x => ⟨(s.invariant_left w.1).mp x.left, (s.invariant_right w.2).mp x.right,
        h.mp x.weak⟩,
    fun y => ⟨(s.invariant_left w.1).mpr y.left, (s.invariant_right w.2).mpr y.right, h.mpr y.weak⟩⟩

abbrev proj : FullSubcat s.Compatible ⥤ FullSubcat s.rightProperty :=
  FullSubcat.map (snd R) (homotopical_snd R) (fun _ x => x.right)

/-- A compatible extension of η to the bare side. -/
structure Extension where
  rightResolution : D ⥤ D
  e : 𝟭 D ⟶ rightResolution
  weakEq {X} : s.rightProperty X → WeakEq (e.app X)
  send : R ⋙ s.comparison ⟶ rightResolution ⋙ R
  send_eq (X) : s.η.app (R.obj X) ≫ send.app X = R.map (e.app X)

namespace Extension
variable {s} (p : s.Extension)

lemma weakEq_send {X : D} (x : s.rightProperty X) : WeakEq (p.send.app X) := by
  rw [← (s.η_R x).right, p.send_eq]
  exact s.homotopical (p.weakEq x)

def base : D ⥤ CommaTo R where
  obj X := ⟨_, _, s.μ.app (R.obj X) ≫ p.send.app X⟩
  map f := homMk (s.resolution.map (R.map f)) (p.rightResolution.map f) (by
    dsimp
    erw [s.μ.naturality_assoc, p.send.naturality, assoc]
    rfl)
  map_id _ := by
    ext
    · exact (R ⋙ s.resolution).map_id _
    · exact p.rightResolution.map_id _
  map_comp _ _ := by
    ext
    · exact (R ⋙ s.resolution).map_comp ..
    · exact p.rightResolution.map_comp ..

def sectionBase : FullSubcat s.rightProperty ⥤ FullSubcat s.Compatible :=
  FullSubcat.lift (FullSubcat.forget _ ⋙ p.base)
    (fun X => ⟨s.resolves X.prop,
      (s.invariant_right (p.weakEq X.prop)).mp X.prop,
      s.weak.comp_mem _ _ (s.μ_R X.prop) (s.weak_le _ (p.weakEq_send X.prop))⟩)
    (fun {X Y} f => ⟨s.resolution_inverts (s.weak_le _ (s.homotopical f.prop)), by
      change WeakEq (p.rightResolution.map f.val)
      rw [← (p.weakEq X.prop).right, ← p.e.naturality]
      exact f.prop.comp (p.weakEq Y.prop)⟩)

def unit : 𝟭 _ ⟶ p.sectionBase ⋙ s.proj :=
  FullSubcat.liftNat (whiskerLeft (FullSubcat.forget _) p.e) (fun X => p.weakEq X.prop)

def extend : CommaTo R ⥤ CommaTo R where
  obj X := ⟨_, _, s.comparison.map X.hom ≫ p.send.app X.right⟩
  map f := homMk (s.comparison.map f.left) (p.rightResolution.map f.right) (by
    dsimp
    erw [← s.comparison.map_comp_assoc, sq, s.comparison.map_comp_assoc, p.send.naturality, assoc]
    rfl)
  map_id _ := by ext; exacts [s.comparison.map_id _,p.rightResolution.map_id _]
  map_comp _ _ := by ext; exacts [s.comparison.map_comp ..,p.rightResolution.map_comp ..]

def enter : 𝟭 _ ⟶ p.extend where
  app X := homMk (s.η.app X.left) (p.e.app X.right)
    (by dsimp [extend]; erw [← s.η.naturality_assoc, p.send_eq]; rfl)
  naturality _ _ _ := by ext; exacts [s.η.naturality _,p.e.naturality _]

lemma weakEq_enter {X} (x : s.Compatible X) : WeakEq (p.enter.app X) :=
  ⟨s.weakEq_η x.left, p.weakEq x.right⟩

def extendCompatible : FullSubcat s.Compatible ⥤ FullSubcat s.Compatible :=
  FullSubcat.lift (FullSubcat.forget _ ⋙ p.extend)
    (fun X => (s.weakEqInvariant (p.weakEq_enter X.prop)).mp X.prop)
    (fun {X Y} f => by
      change WeakEq (p.extend.map _)
      rw [← (p.weakEq_enter X.prop).right, ← p.enter.naturality]
      exact f.prop.comp (p.weakEq_enter Y.prop))

def inclusion : 𝟭 _ ⟶ p.extendCompatible :=
  FullSubcat.liftNat (whiskerLeft (FullSubcat.forget _) p.enter) (fun X => p.weakEq_enter X.prop)

def under : CommaTo R ⥤ CommaTo R where
  obj X := ⟨_, _, s.μ.app X.left ≫ (p.extend.obj X).hom⟩
  map f := homMk (s.resolution.map f.left) (p.extend.map f).right (by
    dsimp
    erw [s.μ.naturality_assoc, sq (p.extend.map f), assoc (s.μ.app _)])
  map_id _ := by ext; exacts [s.resolution.map_id _,p.rightResolution.map_id _]
  map_comp _ _ := by ext; exacts [s.resolution.map_comp ..,p.rightResolution.map_comp ..]

def toExtension : p.under ⟶ p.extend where
  app X := homMk (s.μ.app X.left) (𝟙 _) (by erw [R.map_id, comp_id]; rfl)
  naturality _ _ f := by
    ext
    · exact s.μ.naturality _
    · exact (comp_id _).trans (id_comp _).symm

def toSection : p.under ⟶ snd R ⋙ p.base where
  app X := homMk (s.resolution.map X.hom) (𝟙 _) (by
    erw [R.map_id, comp_id]
    dsimp [under, base, extend]
    erw [s.μ.naturality_assoc])
  naturality _ _ f := by
    ext
    · exact (s.resolution.map_comp ..).symm.trans ((congrArg _ (sq f)).trans
          (s.resolution.map_comp ..))
    · exact (comp_id _).trans (id_comp _).symm

lemma extendCompatible_link : Zigzag p.extendCompatible (s.proj ⋙ p.sectionBase) :=
  FullSubcat.zigzag_of_span s.weakEqInvariant (FullSubcat.forget _ ⋙ p.under)
    (whiskerLeft _ p.toExtension) (whiskerLeft _ p.toSection)
    (fun X => ⟨s.weakEq_μ X.prop.left, WeakEq.id _⟩)
    (fun X => ⟨s.resolution_inverts X.prop.weak, WeakEq.id _⟩)

include p

theorem zigzagEquivalence_proj : ZigzagEquivalence s.proj :=
  ⟨p.sectionBase, p.extendCompatible_link.symm.trans (.of_inv p.inclusion), .of_inv p.unit⟩

end Extension

/-- `ZigzagEquivalence` criterion via trivial attachment. -/
theorem zigzagEquivalence_proj [HasColimitsOfSize.{0, 0} D] {L : C ⥤ D} (a : L ⊣ R)
    (m : MorphismProperty D) [m.IsStableUnderCobaseChange]
    (w : m ≤ equivs D)
    (h : ∀ X, s.rightProperty X → m (L.map (s.η.app (R.obj X)))) :
    ZigzagEquivalence s.proj := by
  let spanLeg : R ⋙ L ⟶ R ⋙ s.comparison ⋙ L :=
    whiskerRight (whiskerLeft R s.η) L
  refine Extension.zigzagEquivalence_proj ⟨pushout spanLeg a.counit, pushout.inr _ _, ?_,
    whiskerLeft (R ⋙ s.comparison) a.unit ≫ whiskerRight (pushout.inl spanLeg a.counit) R, ?_⟩
  · intro X hx
    exact w _ (m.of_isPushout ((IsPushout.of_hasPushout spanLeg a.counit).map
      ((evaluation _ _).obj X)).flip (h X hx))
  · intro X
    have e := NatTrans.congr_app (pushout.condition (f := spanLeg) (g := a.counit)) X
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] at e ⊢
    erw [a.unit.naturality_assoc, ← R.map_comp, e, R.map_comp, ← assoc,
      a.right_triangle_components, id_comp]

variable {t : InvolutionData C} {r : InvolutionData D} (u : r.Intertwiner t R)

lemma compatible_involution
    (p : ∀ {X}, s.leftProperty X → s.leftProperty (t.R.obj X))
    (q : ∀ {X}, s.rightProperty X → s.rightProperty (r.R.obj X))
    (w : t.Preserves s.weak)
    {X} (x : s.Compatible X) :
    s.Compatible ((involution u).R.obj X) :=
  ⟨p x.left, q x.right, s.weak.comp_mem _ _ (w _ x.weak)
    (s.weak_le _ (WeakEq.iso (inv (u.app _))))⟩

variable [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]
variable [HasCofFactorization C] [HasCofFactorization D] [CofCategory C] [CofCategory D]
variable [LocallySmall.{0} C] [LocallySmall.{0} D]

/-- An equivariant pair of solutions. -/
theorem fixed
    {L : C ⥤ D} (a : L ⊣ R)
    (hR : trivialFib D ≤ (trivialFib C).inverseImage R)
    (hw : ZigzagEquivalence s.proj)
    (dt : Homotopical t.R) (dr : Homotopical r.R)
    (ht : t.Preserves (trivialFib C)) (hr : r.Preserves (trivialFib D))
    (p : ∀ {X}, s.leftProperty X → s.leftProperty (t.R.obj X))
    (q : ∀ {X}, s.rightProperty X → s.rightProperty (r.R.obj X))
    (w : t.Preserves s.weak)
    (B : MarkingSystem s.rightProperty) (z : B.Involution r @q)
    (l : DiagramConnected B.Space) :
    ∃ X : CommaTo R, ∃ x : s.Compatible X, ∃ v : (involution u).Equivariant X,
      ∃ b : B.Tag _ x.right, B.Preserved (fixedRight v).hom b (z.turn b) := by
  let B' : MarkingSystem s.Compatible :=
    B.pullback (snd R) (homotopical_snd R) (fun _ x => x.right)
  have l' : DiagramConnected B'.Space := (B.hushed_pullback _ _ _ hw).mpr l
  let z' : B'.Involution (involution u) (fun x => s.compatible_involution u p q w x) :=
    { turn := z.turn
      pres_turn := fun e f => z.pres_turn e.2 f
      step_turn := z.step_turn }
  let := factorization a
  have := cofCategory a hR
  have sust : (involution u).Preserves (trivialFib (CommaTo R)) := by
    intro X Y f e
    obtain ⟨t', r'⟩ := (trivialFib_iff a _).mp e
    exact (trivialFib_iff a _).mpr ⟨ht _ t', hr _ r'⟩
  obtain ⟨X, v, x, b, k⟩ := z'.fixed (involution_homotopical u dt dr) sust s.weakEqInvariant l'
  exact ⟨X, x, v, b, k⟩

end Comparison

end

end OAI.CategoryTheory.DG.CommaTo
