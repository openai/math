import Mathlib.CategoryTheory.Functor.OfSequence
import OAI.CategoryTheory.DG.CellularClasses

/-!
Sequential colimits iterate an endofunctor pointed by the identity. A family of adjunctions
transfers such iterations by simultaneous attachment.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false

open Limits MorphismProperty Arrow

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Property closed under sequential colimits. -/
def SeqColimitClosed (P : C → Prop) : Prop :=
  ∀ ⦃X : ℕ ⥤ C⦄ ⦃c : Cocone X⦄, IsColimit c → (∀ n, P (X.obj n)) → P c.pt

def FactorsThrough (P : C → Prop) {x y : C} (f : x ⟶ y) : Prop :=
  ∃ (z : C) (a : x ⟶ z) (b : z ⟶ y), P z ∧ a ≫ b = f

theorem interleaved {P : C → Prop} (h : SeqColimitClosed P)
    {X : ℕ ⥤ C} {c : Cocone X} (hc : IsColimit c)
    (s : ∀ n : ℕ, FactorsThrough P (X.map (homOfLE (Nat.le_succ n)))) :
    P c.pt := by
  choose z a b hz e using s
  let Y := ofSequence (X := z) (fun n => b n ≫ a (n+1))
  have m (n) : Y.map (homOfLE (Nat.le_succ n)) = b n ≫ a (n+1) :=
    ofSequence_map_homOfLE_succ _ _
  let d : Cocone Y := {
    pt := c.pt
    ι := NatTrans.ofSequence (fun n => b n ≫ c.ι.app (n+1)) (by
      intro n
      erw [m, assoc, ← assoc (a _), e, c.w]
      exact (comp_id _).symm)
  }
  let t : X ⟶ Y := NatTrans.ofSequence a (by
    intro n
    erw [m, ← assoc, e])
  refine h (c := d) {
    desc := fun s => hc.desc ((Cocone.precompose t).obj s)
    fac := ?_
    uniq := ?_
  } hz
  · intro s n
    change (b n ≫ c.ι.app (n+1)) ≫ _ = _
    rw [assoc, hc.fac]
    change b n ≫ a (n+1) ≫ _ = _
    erw [← assoc, ← m, s.w]
  · intro s f hf
    refine hc.uniq ((Cocone.precompose t).obj s) f ?_
    intro n
    change _ = a n ≫ s.ι.app n
    rw [← hf]
    change _ = a n ≫ (b n ≫ c.ι.app (n+1)) ≫ f
    erw [← assoc, ← assoc, e, c.w]

theorem SeqColimitClosed.iso {P : C → Prop} (h : SeqColimitClosed P)
    {x y : C} (e : x ≅ y) (hx : P x) : P y :=
  h (c := (constCocone ℕ x).extend e.hom)
    ((isColimitConstCocone ℕ x).ofIsoColimit (Cocone.ext e (fun _ => rfl))) (fun _ => hx)

theorem seqColimitClosed_arrow [HasColimitsOfShape ℕ C] (N : MorphismProperty C)
    [N.IsStableUnderColimitsOfShape ℕ] :
    SeqColimitClosed (fun f : Arrow C => N f.hom) := by
  intro X c hc h
  exact IsStableUnderColimitsOfShape.condition _ _ _ _
    (isColimitOfPreserves leftFunc hc) (isColimitOfPreserves rightFunc hc)
    (whiskerLeft X leftToRight) h c.pt.hom (fun n => (c.ι.app n).w)

section
variable {J : Type} [SmallCategory J]

def arrowColimit {X : J ⥤ Arrow C} {c : Cocone X}
    (l : IsColimit (leftFunc.mapCocone c))
    (r : IsColimit (rightFunc.mapCocone c)) :
    IsColimit c where
  desc s := homMk (l.desc (leftFunc.mapCocone s)) (r.desc (rightFunc.mapCocone s)) (by
    apply l.hom_ext
    intro j
    rw [l.fac_assoc]
    change (s.ι.app j).left ≫ _ = (c.ι.app j).left ≫ _
    erw [(s.ι.app j).w, ← assoc, (c.ι.app j).w, assoc]
    exact congrArg ((X.obj j).hom ≫ ·) (r.fac (rightFunc.mapCocone s) j).symm)
  fac s j := by
    ext
    · exact l.fac (leftFunc.mapCocone s) j
    · exact r.fac (rightFunc.mapCocone s) j
  uniq s f hf := by
    ext
    · exact l.uniq (leftFunc.mapCocone s) f.left (fun j => congrArg (fun a => a.left) (hf j))
    · exact r.uniq (rightFunc.mapCocone s) f.right (fun j => congrArg (fun a => a.right) (hf j))

theorem preserves_mapArrow [HasColimitsOfShape J C] (T : C ⥤ D)
    [PreservesColimitsOfShape J T] :
    PreservesColimitsOfShape J T.mapArrow where
  preservesColimit := ⟨fun hc => ⟨arrowColimit
    (isColimitOfPreserves T (isColimitOfPreserves leftFunc hc))
    (isColimitOfPreserves T (isColimitOfPreserves rightFunc hc))⟩⟩

end

structure PointedEndofunctor (C : Type u) [Category.{v} C] where
  functor : C ⥤ C
  point : 𝟭 C ⟶ functor

namespace PointedEndofunctor

section
variable (A : PointedEndofunctor C)

def stage : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n+1 => stage n ⋙ A.functor

theorem induction (P : C → Prop) (h : ∀ ⦃x⦄, P x → P (A.functor.obj x))
    {x} (hx : P x) (n : ℕ) : P ((A.stage n).obj x) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact h ih

def chain : ℕ ⥤ (C ⥤ C) :=
  ofSequence (X := A.stage) (fun n => whiskerLeft (A.stage n) A.point)

theorem chain_step (n : ℕ) (x : C) :
    (A.chain.map (homOfLE (Nat.le_succ n))).app x = A.point.app ((A.stage n).obj x) :=
  congr_app (ofSequence_map_homOfLE_succ
    (X := A.stage) (fun n => whiskerLeft (A.stage n) A.point) n) x

variable [HasColimitsOfShape ℕ C]

def iterate : PointedEndofunctor C where
  functor := colimit A.chain
  point := colimit.ι A.chain 0

theorem factorsThrough_stage (T : C ⥤ D) [PreservesColimitsOfShape ℕ T]
    {P : D → Prop} (h : SeqColimitClosed P)
    (x : C) (s : ∀ n, FactorsThrough P (T.map (A.point.app ((A.stage n).obj x)))) :
    P (T.obj (A.iterate.functor.obj x)) := by
  refine interleaved h
    (isColimitOfPreserves ((evaluation C C).obj x ⋙ T) (colimit.isColimit A.chain)) ?_
  intro n
  change FactorsThrough P (T.map ((A.chain.map _).app x))
  rw [A.chain_step]
  exact s n

theorem point_stage (T : C ⥤ D) [PreservesColimitsOfShape ℕ T]
    {M : MorphismProperty D} (h : Cellular M)
    (x : C) (s : ∀ n, M (T.map (A.point.app ((A.stage n).obj x)))) :
    M (T.map (A.iterate.point.app x)) := by
  refine h.seq
    (isColimitOfPreserves ((evaluation C C).obj x ⋙ T) (colimit.isColimit A.chain)) ?_
  intro n
  change M (T.map ((A.chain.map _).app x))
  rw [A.chain_step]
  exact s n

end

variable (A : PointedEndofunctor (Arrow C))

def FixedTarget : Prop := ∀ f : Arrow C, IsIso (A.point.app f).right

def left : Arrow.leftFunc ⟶ A.functor ⋙ Arrow.leftFunc :=
  whiskerRight A.point leftFunc

def right : Arrow.rightFunc ⟶ A.functor ⋙ Arrow.rightFunc :=
  whiskerRight A.point rightFunc

namespace FixedTarget
variable {A}

theorem isoRight (h : A.FixedTarget) : IsIso A.right := by
  have : ∀ f, IsIso (A.right.app f) := h
  exact NatIso.isIso_of_isIso_app A.right

def back (h : A.FixedTarget) : A.functor ⋙ Arrow.rightFunc ⟶ Arrow.rightFunc :=
  letI := h.isoRight
  inv A.right

instance (h : A.FixedTarget) (f : Arrow C) : IsIso (h.back.app f) := by
  have := h.isoRight
  change IsIso ((inv A.right).app f)
  infer_instance

def finish (h : A.FixedTarget) : A.functor ⋙ Arrow.leftFunc ⟶ Arrow.rightFunc :=
  whiskerLeft A.functor leftToRight ≫ h.back

theorem fac (h : A.FixedTarget) :
    A.left ≫ h.finish = leftToRight := by
  have := h.isoRight
  have : A.left ≫ whiskerLeft A.functor leftToRight = leftToRight ≫ A.right := by
    ext f
    exact (A.point.app f).w
  rw [finish, ← assoc, this, assoc]
  change _ ≫ A.right ≫ inv A.right = _
  erw [IsIso.hom_inv_id, comp_id]

def factor (h : A.FixedTarget) (M N : MorphismProperty C)
    (l : ∀ f : Arrow C, M (A.point.app f).left)
    (r : ∀ f : Arrow C, N (h.finish.app f)) :
    FunctorialFactorizationData M N where
  Z := A.functor ⋙ Arrow.leftFunc
  i := A.left
  p := h.finish
  fac := h.fac
  hi := l
  hp := r

variable [HasColimitsOfShape ℕ C]

theorem iterate (h : A.FixedTarget) : A.iterate.FixedTarget := by
  intro f
  have k : Cellular (isomorphisms C) := by
    have e : isomorphisms C = (⊤ : MorphismProperty C).llp := by
      ext x y f
      constructor
      · intro (hf : IsIso f)
        exact llp_of_isIso _ _
      · intro hf
        have := hf f trivial
        let s : CommSq (𝟙 x) f f (𝟙 y) := ⟨by simp⟩
        exact (show IsIso f from ⟨s.lift, s.fac_left, s.fac_right⟩)
    rw [e]
    exact cellular_llp _
  exact A.point_stage Arrow.rightFunc k f (fun _ => h _)

theorem finish_factorsThrough (h : A.FixedTarget) [HasColimitsOfShape ℕ D]
    (T : C ⥤ D) [PreservesColimitsOfShape ℕ T] (N : MorphismProperty D)
    [N.IsStableUnderColimitsOfShape ℕ]
    (s : ∀ f, FactorsThrough (fun g : Arrow D => N g.hom) (T.mapArrow.map (A.point.app f)))
    (f : Arrow C) : N (T.map (h.iterate.finish.app f)) := by
  have : PreservesColimitsOfShape ℕ T.mapArrow := preserves_mapArrow T
  let e : A.iterate.functor.obj f ≅ Arrow.mk (h.iterate.finish.app f) :=
    Arrow.isoMk (Iso.refl _) (asIso (h.iterate.back.app f)) (by
      rw [Iso.refl_hom, id_comp]
      rfl)
  exact (seqColimitClosed_arrow N).iso (T.mapArrow.mapIso e)
    (A.factorsThrough_stage T.mapArrow (seqColimitClosed_arrow N) f (fun _ => s _))

end FixedTarget
end PointedEndofunctor

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false

open Limits MorphismProperty

variable {I : Type}

structure AdjunctionFamily (C : Type u) [Category.{v} C]
    (D : I → Type u') [∀ i, Category.{v'} (D i)] where
  R : ∀ i, C ⥤ D i
  L : ∀ i, D i ⥤ C
  adj : ∀ i, L i ⊣ R i

variable {C : Type u} [Category.{v} C] {D : I → Type u'} [∀ i, Category.{v'} (D i)]

namespace AdjunctionFamily
variable (J : AdjunctionFamily C D)

@[simps L R]
def arrows : AdjunctionFamily (Arrow C) (fun i => Arrow (D i)) where
  L i := (J.L i).mapArrow
  R i := (J.R i).mapArrow
  adj i := {
    unit := (mapArrowFunctor _ _).map (J.adj i).unit
    counit := (mapArrowFunctor _ _).map (J.adj i).counit
    left_triangle_components := by
      intro f
      ext
      · exact (J.adj i).left_triangle_components f.left
      · exact (J.adj i).left_triangle_components f.right
    right_triangle_components := by
      intro f
      ext
      · exact (J.adj i).right_triangle_components f.left
      · exact (J.adj i).right_triangle_components f.right
  }

variable [HasColimitsOfSize.{0, 0} C]

variable (A : ∀ i, PointedEndofunctor (D i))

/-- Domain diagram for the coproduct of cells. -/
def sourceFamily : Discrete I ⥤ C ⥤ C :=
  Discrete.functor (fun i => J.R i ⋙ J.L i)

def targetFamily : Discrete I ⥤ C ⥤ C :=
  Discrete.functor (fun i => J.R i ⋙ (A i).functor ⋙ J.L i)

def unitFamily : J.sourceFamily ⟶ J.targetFamily A where
  app i := whiskerLeft (J.R i.as) (whiskerRight (A i.as).point (J.L i.as))
  naturality := by rintro ⟨x⟩ ⟨y⟩ ⟨e⟩; cases e; exact (id_comp _).trans (comp_id _).symm

def counit : colimit J.sourceFamily ⟶ 𝟭 C :=
  colimit.desc _ ⟨_, {
    app := fun i => (J.adj i.as).counit
    naturality := by rintro ⟨x⟩ ⟨y⟩ ⟨e⟩; cases e; exact (id_comp _).trans (comp_id _).symm
  }⟩

def attach : PointedEndofunctor C where
  functor := pushout J.counit (colimMap (J.unitFamily A))
  point := pushout.inl _ _

theorem attach_factors (x : C) (i : I) :
    ∃ g, (A i).point.app ((J.R i).obj x) ≫ g =
      (J.R i).map ((J.attach A).point.app x) := by
  let b : J.R i ⋙ (A i).functor ⋙ J.L i ⟶ (J.attach A).functor :=
    colimit.ι (J.targetFamily A) (Discrete.mk i) ≫ pushout.inr _ _
  refine ⟨(J.adj i).unit.app _ ≫ (J.R i).map (b.app x), ?_⟩
  have e : (J.unitFamily A).app (Discrete.mk i) ≫ b =
      (J.adj i).counit ≫ (J.attach A).point := by
    unfold b
    erw [← ι_colimMap_assoc, ← pushout.condition, ← assoc]
    unfold counit
    erw [colimit.ι_desc]
    rfl
  have a : (J.L i).map ((A i).point.app ((J.R i).obj x)) ≫ b.app x =
      (J.adj i).counit.app x ≫ (J.attach A).point.app x :=
    congr_app e x
  erw [← assoc, (J.adj i).unit.naturality, CategoryTheory.Functor.comp_map, assoc,
    ← (J.R i).map_comp, a, (J.R i).map_comp, ← assoc,
    (J.adj i).right_triangle_components, id_comp]

theorem attach_cell {M : MorphismProperty C} (h : Cellular M)
    (x : C)
    (s : ∀ i, M ((J.L i).map ((A i).point.app ((J.R i).obj x)))) :
    M ((J.attach A).point.app x) := by
  let E := (evaluation C C).obj x
  have k := h.pull (show PreservesConnectedColimits E from fun _ _ _ => inferInstance)
  have := k.push
  have := k.coprod
  change M.inverseImage E (pushout.inl J.counit (colimMap (J.unitFamily A)))
  exact (M.inverseImage E).pushout_inl _ _
    (MorphismProperty.colimMap _ (fun i => s i.as))

end AdjunctionFamily

theorem cellular_iso : Cellular (isomorphisms C) := by
  have e : isomorphisms C = (⊤ : MorphismProperty C).llp := by
    ext x y f
    constructor
    · intro (hf : IsIso f)
      exact llp_of_isIso _ _
    · intro hf
      have := hf f trivial
      let s : CommSq (𝟙 x) f f (𝟙 y) := ⟨by simp⟩
      exact (show IsIso f from ⟨s.lift, s.fac_left, s.fac_right⟩)
  rw [e]
  exact cellular_llp _

namespace PointedEndofunctor
variable {M N : MorphismProperty C} (d : FunctorialFactorizationData M N)

def ofFactor : PointedEndofunctor (Arrow C) where
  functor := {
    obj := fun f => Arrow.mk (d.p.app f)
    map := fun g => Arrow.homMk (d.Z.map g) g.right (d.p.naturality g)
    map_id := by
      intro f
      ext
      · exact d.Z.map_id _
      · rfl
    map_comp := by
      intro _ _ _ f g
      ext
      · exact d.Z.map_comp _ _
      · rfl
  }
  point := {
    app := fun f => Arrow.homMk (d.i.app f) (𝟙 _) (by erw [d.fac_app, comp_id]; rfl)
    naturality := by
      intro _ _ g
      ext
      · exact d.i.naturality g
      · exact (comp_id _).trans (id_comp _).symm
  }

end PointedEndofunctor

namespace AdjunctionFamily

variable (J : AdjunctionFamily C D)

def rightPreimage (n : ∀ i, MorphismProperty (D i)) : MorphismProperty C :=
  fun _ _ f => ∀ i, n i ((J.R i).map f)

def LeftPreserves (m : ∀ i, MorphismProperty (D i)) (M : MorphismProperty C) : Prop :=
  ∀ i, m i ≤ M.inverseImage (J.L i)

variable [HasColimitsOfSize.{0, 0} C]
    {m n : ∀ i, MorphismProperty (D i)}
    (d : ∀ i, FunctorialFactorizationData (m i) (n i))

local instance : HasColimitsOfSize.{0,0} (Arrow C) where
  has_colimits_of_shape _ _ := inferInstance

def step : PointedEndofunctor (Arrow C) :=
  J.arrows.attach (fun i => PointedEndofunctor.ofFactor (d i))

theorem fixedTarget : (J.step d).FixedTarget := by
  intro f
  have sticky : PreservesConnectedColimits (Arrow.rightFunc : Arrow C ⥤ C) :=
    fun _ _ _ => inferInstance
  refine J.arrows.attach_cell (fun i => PointedEndofunctor.ofFactor (d i))
    (cellular_iso.pull sticky) f (fun i => ?_)
  change IsIso ((J.L i).map (𝟙 _))
  infer_instance

theorem left_step {M : MorphismProperty C} (h : Cellular M)
    (f : Arrow C)
    (s : ∀ i, M ((J.L i).map ((d i).i.app ((J.R i).mapArrow.obj f)))) :
    M ((J.step d).point.app f).left := by
  have sticky : PreservesConnectedColimits (Arrow.leftFunc : Arrow C ⥤ C) :=
    fun _ _ _ => inferInstance
  exact J.arrows.attach_cell (fun i => PointedEndofunctor.ofFactor (d i)) (h.pull sticky) f s

theorem left_iterate {M : MorphismProperty C} (h : Cellular M)
    (s : J.LeftPreserves m M)
    (f : Arrow C) :
    M ((J.step d).iterate.point.app f).left :=
  (J.step d).point_stage Arrow.leftFunc h f
    (fun _ => J.left_step d h _ (fun i => s i _ ((d i).hi _)))

variable [∀ i, HasColimitsOfShape ℕ (D i)]
    [∀ i, PreservesColimitsOfShape ℕ (J.R i)]
    [∀ i, (n i).IsStableUnderColimitsOfShape ℕ]
    {M : MorphismProperty C}

theorem right_iterate (f : Arrow C) :
    J.rightPreimage n ((J.fixedTarget d).iterate.finish.app f) := by
  intro i
  refine (J.fixedTarget d).finish_factorsThrough (J.R i) (n i) ?_ f
  intro g
  obtain ⟨p, e⟩ := J.arrows.attach_factors (fun i => PointedEndofunctor.ofFactor (d i)) g i
  exact ⟨_, _, p, (d i).hp _, e⟩

def transfer (h : Cellular M) (s : J.LeftPreserves m M) :
    FunctorialFactorizationData M (J.rightPreimage n) :=
  (J.fixedTarget d).iterate.factor _ _ (J.left_iterate d h s) (J.right_iterate d)

theorem trivial_transfer [Relative C] [∀ i, Relative (D i)]
    (h : Cellular M) (s : J.LeftPreserves m M)
    (r : ∀ i, Homotopical (J.R i)) (w : ∀ i, n i ≤ equivs (D i))
    {E : MorphismProperty C} (k : Cellular E) (wk : E ≤ equivs C)
    (t : J.LeftPreserves (fun i => m i ⊓ equivs (D i)) E)
    (f : Arrow C) (hf : WeakEq f.hom) :
    E ((J.transfer d h s).i.app f) := by
  have next (g : Arrow C) (wg : WeakEq g.hom) :
      E ((J.step d).point.app g).left := by
    refine J.left_step d k g (fun i => t i _ ⟨(d i).hi _, ?_⟩)
    refine (WeakEq.left (w i _ ((d i).hp ((J.R i).mapArrow.obj g)))).mp ?_
    rw [FunctorialFactorizationData.fac_app]
    exact r i wg
  refine (J.step d).point_stage Arrow.leftFunc k f (fun n => next _
    ((J.step d).induction (fun g => WeakEq g.hom) ?_ hf n))
  intro g wg
  apply (WeakEq.right (wk _ (next g wg))).mp
  erw [((J.step d).point.app g).w]
  have := J.fixedTarget d g
  exact wg.comp (WeakEq.iso _)

end AdjunctionFamily

namespace AdjunctionFamily
variable (J : AdjunctionFamily C D) [∀ i, HasCofFactorization (D i)]

abbrev trivialFib : MorphismProperty C :=
  J.rightPreimage (fun i => DG.trivialFib (D i))

theorem preserves_leftClass : J.LeftPreserves (fun i => cof (D i)) J.trivialFib.llp :=
  fun i _ _ g hg _ _ f hf =>
    ((J.adj i).hasLiftingProperty_iff g f).mpr (hg _ (hf i))

variable [HasColimitsOfSize.{0, 0} C] [∀ i, HasColimitsOfShape ℕ (D i)]
    [∀ i, PreservesColimitsOfShape ℕ (J.R i)]

@[implicit_reducible]
def projective : HasCofFactorization C where
  tf := J.trivialFib
  factor := ⟨⟨J.transfer (fun i => functorialFactorizationData (cof (D i)) (DG.trivialFib (D i))) (cellular_llp _) J.preserves_leftClass⟩⟩
  retract := ⟨fun r hg i => IsStableUnderRetracts.of_retract (r.map (J.R i)) (hg i)⟩
  seq := by
    constructor
    intro _ _ _ _ x y f hf g e i
    have := stable_preserved (M := DG.trivialFib (D i)) ℕ (J.R i)
    exact IsStableUnderColimitsOfShape.condition (W := (DG.trivialFib (D i)).inverseImage (J.R i))
      _ _ _ _ x y f (fun j => hf j i) g e

/-- The projective cofibrations are generated by free cofibrations. -/
theorem generated {E : MorphismProperty C}
    (k : Cellular E) (t : J.LeftPreserves (fun i => cof (D i)) E) :
    J.trivialFib.llp ≤ E := by
  intro _ _ f hf
  let d := J.transfer (fun i => functorialFactorizationData (cof (D i)) (DG.trivialFib (D i))) k t
  let g := d.factorizationData f
  have := k.retract
  have := hf _ g.hp
  exact IsStableUnderRetracts.of_retract (RetractArrow.ofLeftLiftingProperty g.fac) g.hi

theorem trivial_generated [Relative C] [∀ i, Relative (D i)] [∀ i, CofCategory (D i)]
    (r : ∀ i, Homotopical (J.R i))
    {E : MorphismProperty C} (k : Cellular E) (wk : E ≤ equivs C)
    (t : J.LeftPreserves (fun i => cof (D i) ⊓ equivs (D i)) E) :
    J.trivialFib.llp ⊓ equivs C ≤ E := by
  rintro _ _ f ⟨hf, wf⟩
  let d :=
    J.transfer (fun i => functorialFactorizationData (cof (D i)) (DG.trivialFib (D i)))
      (cellular_llp _) J.preserves_leftClass
  let g := d.factorizationData f
  have := k.retract
  have := hf _ g.hp
  apply IsStableUnderRetracts.of_retract (RetractArrow.ofLeftLiftingProperty g.fac)
  exact J.trivial_transfer (fun i => functorialFactorizationData (cof (D i)) (DG.trivialFib (D i)))
    (cellular_llp _) J.preserves_leftClass r (fun _ => CofCategory.trivial) k wk t (Arrow.mk f) wf

end AdjunctionFamily

variable [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C] [Relative C]
  [∀ i, HasColimitsOfSize.{0, 0} (D i)]
  [∀ i, HasCofFactorization (D i)] [∀ i, Relative (D i)] [∀ i, CofCategory (D i)]

theorem cofCategory_detect (T : ∀ i, C ⥤ D i)
    (sticky : ∀ i, PreservesConnectedColimits (T i))
    (detect : ∀ ⦃x y : C⦄ (f : x ⟶ y), WeakEq f ↔ ∀ i, WeakEq ((T i).map f))
    (trivial : trivialFib C ≤ equivs C)
    (left : ∀ i, cof C ≤ (cof (D i)).inverseImage (T i)) :
    CofCategory C where
  trivial := trivial
  sat f hf := by
    apply (detect f).mpr
    intro i
    have d : Homotopical (T i) := fun _ _ g w => (detect g).mp w i
    apply CofCategory.sat
    rw [← d.map_ho]
    exact inferInstanceAs (IsIso (d.lift.map (ho f)))
  seq := by
    constructor
    intro _ _ _ _ x y f hf g e
    apply (detect g).mpr
    intro i
    have := sticky i ℕ
    have : (equivs (D i)).IsStableUnderColimitsOfShape ℕ := CofCategory.seq
    have := stable_preserved (M := equivs (D i)) ℕ (T i)
    exact IsStableUnderColimitsOfShape.condition (W := (equivs (D i)).inverseImage (T i))
      _ _ _ _ x y f (fun n => (detect _).mp (hf n) i) g e
  coprod := by
    constructor
    intro I
    constructor
    intro _ _ _ _ x y f hf g e
    constructor
    · exact IsStableUnderColimitsOfShape.condition _ _ _ _ x y f (fun n => (hf n).1) g e
    apply (detect g).mpr
    intro i
    have := (cellular_trivial.pull (sticky i)).coprod
    exact (IsStableUnderColimitsOfShape.condition
      (W := (cof (D i) ⊓ equivs (D i)).inverseImage (T i))
      _ _ _ _ x y f
      (fun n => ⟨left i _ (hf n).1, (detect _).mp (hf n).2 i⟩) g e).2
  push := by
    constructor
    rintro _ _ _ _ _ _ _ _ s ⟨hf, wf⟩
    refine ⟨IsStableUnderCobaseChange.of_isPushout s hf, (detect _).mpr fun i => ?_⟩
    have := (cellular_trivial.pull (sticky i)).push
    exact (IsStableUnderCobaseChange.of_isPushout
      (P := (cof (D i) ⊓ equivs (D i)).inverseImage (T i))
      s ⟨left i _ hf, (detect _).mp wf i⟩).2

end

end OAI.CategoryTheory.DG
