import OAI.CategoryTheory.DG.IndexedTensor
import OAI.CategoryTheory.DG.MatchingObject
import OAI.CategoryTheory.DG.MatchingPullback

/-!
The category of elements of a lax monoidal functor carries labelled subset diagrams. Matching
conditions transfer along its forgetful functor.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v v' v'' u u' u''
universe w

variable {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u'} [Category.{v'} D]
    [MonoidalCategory D] [SymmetricCategory D]
  {F : LaxLabels.{w} C}

namespace LaxLabels

structure Total (F : LaxLabels.{w} C) where
  base : C
  label : F.obj base

namespace Total
variable {X Y Z : F.Total}

structure Hom (X Y : F.Total) where
  base : X.base ⟶ Y.base
  comm : F.map base X.label = Y.label

private theorem hom_ext_raw {f g : Hom X Y} (e : f.base = g.base) : f = g := by
  cases f
  cases g
  cases e
  rfl

instance : Category.{v} F.Total where
  Hom := Hom
  id X := ⟨𝟙 _, F.map_id _⟩
  comp f g := ⟨f.base ≫ g.base, by rw [F.map_comp, f.comm, g.comm]⟩
  id_comp f := hom_ext_raw (id_comp f.base)
  comp_id f := hom_ext_raw (comp_id f.base)
  assoc f g h := hom_ext_raw (Category.assoc f.base g.base h.base)

@[ext]
theorem hom_ext {f g : X ⟶ Y} (e : f.base = g.base) : f = g :=
  hom_ext_raw e

def iso (e : X.base ≅ Y.base) (h : F.map e.hom X.label = Y.label) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by rw [← h, F.map_hom_inv]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

instance : MonoidalCategory F.Total where
  tensorObj X Y := ⟨_, F.pair X.label Y.label⟩
  tensorUnit := ⟨_, F.unit⟩
  whiskerLeft X _ _ f :=
    ⟨X.base ◁ f.base, (F.map_whiskerLeft ..).trans (by rw [f.comm])⟩
  whiskerRight f X :=
    ⟨f.base ▷ X.base, (F.map_whiskerRight ..).trans (by rw [f.comm])⟩
  tensorHom f g :=
    ⟨f.base ⊗ₘ g.base, (F.map_tensor ..).trans (by rw [f.comm, g.comm])⟩
  associator X Y Z := iso (α_ _ _ _) (F.assoc _ _ _)
  leftUnitor X := iso (λ_ _) (F.left _)
  rightUnitor X := iso (ρ_ _) (F.right _)
  tensorHom_def f g := hom_ext (tensorHom_def f.base g.base)
  id_tensorHom_id X Y := hom_ext (id_tensorHom_id X.base Y.base)
  tensorHom_comp_tensorHom f g h k :=
    hom_ext (tensorHom_comp_tensorHom f.base g.base h.base k.base)
  whiskerLeft_id X Y := hom_ext (whiskerLeft_id X.base Y.base)
  id_whiskerRight X Y := hom_ext (id_whiskerRight X.base Y.base)

  associator_naturality f g h :=
    hom_ext (associator_naturality f.base g.base h.base)
  leftUnitor_naturality f := hom_ext (leftUnitor_naturality f.base)
  rightUnitor_naturality f := hom_ext (rightUnitor_naturality f.base)
  pentagon W X Y Z := hom_ext (pentagon W.base X.base Y.base Z.base)
  triangle X Y := hom_ext (triangle X.base Y.base)

open BraidedCategory in
instance : SymmetricCategory F.Total where
  braiding _ _ := iso (β_ _ _) (F.flip _ _)
  braiding_naturality_right X _ _ f :=
    hom_ext (braiding_naturality_right X.base f.base)
  braiding_naturality_left f X :=
    hom_ext (braiding_naturality_left f.base X.base)
  hexagon_forward X Y Z :=
    hom_ext (hexagon_forward X.base Y.base Z.base)
  hexagon_reverse X Y Z :=
    hom_ext (hexagon_reverse X.base Y.base Z.base)
  symmetry X Y := hom_ext (SymmetricCategory.symmetry X.base Y.base)

end Total

def forget (F : LaxLabels.{w} C) : F.Total ⥤ C where
  obj := Total.base
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

instance : F.forget.Faithful where
  map_injective := Total.hom_ext

def liftHom {X Y : C} (f : X ⟶ Y) (x : F.obj X) :
    (⟨X, x⟩ : F.Total) ⟶ ⟨Y, F.map f x⟩ :=
  ⟨f, rfl⟩

/-- Sends cones limiting on bases to limiting cones. -/
def DetectsLimits {D : Type u'} [Category.{v'} D] (G : F.Total ⥤ D) : Prop :=
  ∀ ⦃J : Type⦄ [SmallCategory J] ⦃K : J ⥤ F.Total⦄ (c : Cone K),
    IsLimit (F.forget.mapCone c) → Nonempty (IsLimit (G.mapCone c))

/-- Labels factor uniquely over tensors. -/
structure Strong (F : LaxLabels.{w} C) : Prop where
  unit (x : F.obj (𝟙_ C)) : x = F.unit
  pair (X Y : C) :
    Function.Bijective (fun p : F.obj X × F.obj Y => F.pair p.1 p.2)

end LaxLabels

variable [HasLimitsOfSize.{0, 0} C]

/-- Root test for an arbitrary morphism property. -/
def DetectsFromMatching (W : MorphismProperty C) : Prop :=
  ∀ ⦃I : Type⦄ [Finite I] ⦃R S : SubsetDiagram I C⦄ (f : R ⟶ S),
    (∀ s, W (f.relMatching s)) → W (f.app Set.univ)

theorem MatchingAcyclicity.detectsTrivialFib [HasCofFactorization C] [h : MatchingAcyclicity C] :
    DetectsFromMatching (trivialFib C) :=
  matchingAcyclicity_iff_detectsTrivialFib.mp h

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v v' v'' u u' u''
universe w

variable {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u'} [Category.{v'} D]
    [MonoidalCategory D] [SymmetricCategory D]
  {F : LaxLabels.{w} C}

namespace LaxLabels.Strong

variable (h : F.Strong) {I : Type} {R : SubsetDiagram I C}
    (x : F.obj (R.obj Set.univ))

include h

theorem pair_inj {X Y} {a a' : F.obj X} {b b' : F.obj Y}
    (e : F.pair a b = F.pair a' b') :
    a = a' ∧ b = b' :=
  Prod.mk.inj ((h.pair X Y).injective (a₁ := (a, b)) (a₂ := (a', b')) e)

omit h in
private theorem panel (s : Set I) : DisjointUnion Set.univ s sᶜ :=
  ⟨disjoint_compl_right, Set.union_compl_self _⟩

private def label (s : Set I) : F.obj (R.obj s) :=
  ((h.pair _ _).surjective (F.map (R.decompose (panel s)) x)).choose.1

private theorem projects {s t} (p : DisjointUnion Set.univ s t) :
    ∃ y, F.map (R.decompose p) x = F.pair (h.label x s) y := by
  have e : t = sᶜ := by
    ext i
    rw [Set.mem_compl_iff]
    refine ⟨fun hi => Set.disjoint_left.mp p.flip.disj hi, ?_⟩
    intro hi
    have : i ∈ s ∪ t := p.union_eq.symm ▸ Set.mem_univ i
    exact Or.resolve_left this hi
  subst t
  exact ⟨_, ((h.pair _ _).surjective (F.map (R.decompose p) x)).choose_spec.symm⟩

private theorem first {s a b} (p : DisjointUnion s a b)
    {y z} (e : F.map (R.decompose p) (h.label x s) = F.pair y z) :
    y = h.label x a := by
  have l := panel s
  obtain ⟨q, r⟩ := l.reassoc p
  obtain ⟨u, hu⟩ := h.projects x l
  obtain ⟨v, hv⟩ := h.projects x q
  have w := congrArg (fun f => F.map f x) (R.decompose_coassoc l q p r)
  rw [F.map_comp, F.map_comp, hu, F.map_whiskerRight,
    e, F.assoc, F.map_comp, hv, F.map_whiskerLeft] at w
  exact (h.pair_inj w).1

def spread : F.Input R where
  get := h.label x
  unit := h.unit _
  decompose p := by
    obtain ⟨⟨y, z⟩, e⟩ := (h.pair _ _).surjective (F.map (R.decompose p) (h.label x _))
    have e : F.map (R.decompose p) (h.label x _) = F.pair y z := e.symm
    have e' : F.map (R.decompose p.flip) (h.label x _) = F.pair z y := by
      rw [R.decompose_flip p, F.map_comp, e, F.flip]
    rw [e, h.first x p e, h.first x p.flip e']

@[simp]
theorem spread_univ : (h.spread x).get Set.univ = x := by
  obtain ⟨y, hy⟩ := h.projects x (.emptyRight Set.univ)
  rw [R.decompose_emptyRight_eq, F.map_comp, F.right_inv, F.map_whiskerLeft] at hy
  exact (h.pair_inj hy).1.symm

end LaxLabels.Strong

end

end OAI.CategoryTheory.DG

/-! ## Transfer through tensor labels -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v v' v'' u u' u''
universe w

variable {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u'} [Category.{v'} D]
    [MonoidalCategory D] [SymmetricCategory D]
  {F : LaxLabels.{w} C}
  {I : Type} {R S : SubsetDiagram I C}

set_option backward.isDefEq.respectTransparency false

open Functor.OplaxMonoidal

namespace SubsetDiagram

private structure MatchingCone (R : SubsetDiagram I C) (x : Set I) where
  fork : Multifork (R.index x)
  toMatching : R.obj x ⟶ fork.pt
  leg {a b} (p : ProperSplit x a b) :
    toMatching ≫ fork.ι ⟨_, _, p⟩ = R.split p

private structure MatchingSquare (f : R ⟶ S) (x : Set I) where
  L : SubsetDiagram.MatchingCone R x
  R' : SubsetDiagram.MatchingCone S x
  matchMap : L.fork.pt ⟶ R'.fork.pt
  pb : PullbackCone matchMap R'.toMatching
  relMatching : R.obj x ⟶ pb.pt
  match_leg {a b} (p : ProperSplit x a b) :
    matchMap ≫ R'.fork.ι ⟨_, _, p⟩ =
      L.fork.ι ⟨_, _, p⟩ ≫ (f.app a ⊗ₘ f.app b)
  fst : relMatching ≫ pb.fst = L.toMatching
  snd : relMatching ≫ pb.snd = f.app x

variable {x : Set I} [HasLimitsOfSize.{0, 0} D]
  {G : C ⥤ D} [G.Braided]

private theorem MatchingCone.over (c : SubsetDiagram.MatchingCone R x)
    (h : IsLimit (G.mapCone c.fork)) :
    ∃ e : G.obj c.fork.pt ≅ ((post I G).obj R).matching x,
      G.map c.toMatching ≫ e.hom = ((post I G).obj R).toMatching x ∧
        ∀ ⦃a b⦄ (p : ProperSplit x a b), e.hom ≫ ((post I G).obj R).leg p =
          G.map (c.fork.ι ⟨_, _, p⟩) ≫ δ G _ _ := by
  let h' := (IsLimit.postcomposeHomEquiv (asIso (postIndex G R x)) _).symm h
  let e := h'.conePointUniqueUpToIso (limit.isLimit _)
  have leg {a b} (p : ProperSplit x a b) :
      e.hom ≫ ((post I G).obj R).leg p =
        G.map (c.fork.ι ⟨_, _, p⟩) ≫ δ G _ _ :=
    h'.conePointUniqueUpToIso_hom_comp _ (.left ⟨_, _, p⟩)
  refine ⟨e, ?_, fun _ _ => leg⟩
  apply hom_ext
  intro a b p
  erw [assoc, leg, ← G.map_comp_assoc, c.leg, toMatching_leg, post_split]

private theorem MatchingSquare.over {f : R ⟶ S} (c : MatchingSquare f x)
    (hl : IsLimit (G.mapCone c.L.fork))
    (hr : IsLimit (G.mapCone c.R'.fork))
    (hp : IsLimit (G.mapCone c.pb))
    (W : MorphismProperty D) [W.RespectsIso] :
    W (G.map c.relMatching) ↔ W (((post I G).map f).relMatching x) := by
  obtain ⟨l, lt, ll⟩ := c.L.over hl
  obtain ⟨r, rt, rl⟩ := c.R'.over hr
  have pb : IsPullback (G.map c.pb.fst) (G.map c.pb.snd)
      (G.map c.matchMap) (G.map c.R'.toMatching) :=
    IsPullback.of_isLimit (c.pb.isLimitMapConeEquiv G hp)

  let g := (post I G).map f
  have q : IsPullback (G.map c.pb.fst ≫ l.hom) (G.map c.pb.snd)
      (g.matching x) (((post I G).obj S).toMatching x) := by
    refine pb.of_iso (Iso.refl _) l (Iso.refl _) r (by simp) (by simp)
      ?_ (by simpa using rt)
    apply hom_ext
    intro a b p
    dsimp only [g]
    erw [assoc, rl, ← G.map_comp_assoc, c.match_leg, G.map_comp_assoc,
      assoc, Hom.matching_leg, ← assoc l.hom, ll, assoc, post_map_app, post_map_app, δ_natural G]

  let e := IsPullback.isoIsPullback _ _ q (IsPullback.of_hasPullback _ _)
  have w : G.map c.relMatching ≫ e.hom = g.relMatching x := by
    apply pullback.hom_ext
    · erw [assoc, IsPullback.isoIsPullback_hom_fst, ← G.map_comp_assoc,
        c.fst, lt, Hom.relMatching_fst]
    erw [assoc, IsPullback.isoIsPullback_hom_snd, ← G.map_comp,
      c.snd, Hom.relMatching_snd, post_map_app]
  change _ ↔ W (g.relMatching x)
  rw [← w, W.cancel_right_of_respectsIso]

end SubsetDiagram

variable [HasLimitsOfSize.{0, 0} C] [HasLimitsOfSize.{0, 0} D]
  {W : MorphismProperty D} [W.RespectsIso]

open SubsetDiagram

theorem SubsetDiagram.post_relMatching_iff [Finite I]
    (G : C ⥤ D) [G.Braided] [PreservesFiniteLimits G]
    (f : R ⟶ S) (x : Set I) :
    W (G.map (f.relMatching x)) ↔ W (((post I G).map f).relMatching x) := by
  let := index_small x
  let cap (T : SubsetDiagram I C) : SubsetDiagram.MatchingCone T x :=
    ⟨limit.cone _, T.toMatching x, fun p => T.toMatching_leg p⟩
  let clasp : MatchingSquare f x := {
    L := cap R
    R' := cap S
    matchMap := f.matching x
    pb := limit.cone _
    relMatching := f.relMatching x
    match_leg := fun p => f.matching_leg p
    fst := f.relMatching_fst x
    snd := f.relMatching_snd x
  }
  exact clasp.over
    (isLimitOfPreserves G (limit.isLimit _))
    (isLimitOfPreserves G (limit.isLimit _))
    (isLimitOfPreserves G (limit.isLimit _))
    W

/-- Transfer of root test along a finite-limit-preserving braided functor. -/
theorem DetectsFromMatching.transfer [Finite I]
    (test : DetectsFromMatching W)
    (G : C ⥤ D) [G.Braided] [PreservesFiniteLimits G]
    (f : R ⟶ S)
    (gaps : ∀ s, W (G.map (f.relMatching s))) :
    W (G.map (f.app Set.univ)) :=
  test ((post I G).map f) (fun s => (post_relMatching_iff G f s).mp (gaps s))

namespace LaxLabels.Input

variable (a : F.Input R)

def total : SubsetDiagram I F.Total where
  obj s := ⟨_, a.get s⟩
  unit := Total.iso R.unit a.unit
  split p := ⟨R.split p, a.split p⟩
  flip p := Total.hom_ext (R.flip p)
  coassoc p q r s := Total.hom_ext (R.coassoc p q r s)

def totalMap (f : R ⟶ S) : a.total ⟶ (a.push f).total where
  app x := liftHom (f.app x) (a.get x)
  unit := Total.hom_ext f.unit
  split p := Total.hom_ext (f.split p)

private def matchingCone (x : Set I) : SubsetDiagram.MatchingCone a.total x where
  fork := Multifork.ofι _ ⟨_, F.map (R.toMatching x) (a.get x)⟩
    (fun t => ⟨R.leg t.p, by
      change F.map (R.leg t.p) (F.map _ _) = _
      rw [← F.map_comp, R.toMatching_leg, a.split]; rfl⟩)
    (by
      rintro (t|t)
      · exact Total.hom_ext ((comp_id _).trans (R.leg_flip t.p))
      exact Total.hom_ext (R.leg_assoc t.p t.q t.r t.s))
  toMatching := liftHom (R.toMatching x) (a.get x)
  leg p := Total.hom_ext (R.toMatching_leg p)

open WalkingMulticospan.Hom in
private def matchingConeLim (x : Set I) :
    IsLimit (F.forget.mapCone (a.matchingCone x).fork) := by
  let c := F.forget.mapCone (a.matchingCone x).fork
  let fam (s : Cone ((a.total.index x).multicospan ⋙ F.forget)) :
      R.Family x s.pt := {
    val := fun p => s.π.app (.left ⟨_, _, p⟩)
    flip := by
      intro u v p
      let t : (shape x).R := .inl ⟨_, _, p⟩
      exact (comp_id _).symm.trans ((s.w (fst t)).trans (s.w (snd t)).symm)
    coassoc := by
      intro _ _ _ _ _ p q r l
      let t : (shape x).R := .inr ⟨_, _, _, _, _, p, q, r, l⟩
      exact (s.w (fst t)).trans (s.w (snd t)).symm
  }
  have fac (s) (t : (shape x).L) :
      R.lift (fam s) ≫ c.π.app (.left t) = s.π.app (.left t) :=
    R.lift_leg _ t.p
  change IsLimit c
  refine ⟨fun s => R.lift (fam s), ?_, ?_⟩
  · rintro s (t|t)
    · exact fac s t
    erw [← c.w (fst t), ← Category.assoc, fac, s.w]
  intro s m hm
  exact R.hom_ext (fun p => (hm (.left ⟨_, _, p⟩)).trans
    (fac s ⟨_, _, p⟩).symm)

private def matchingSquare (f : R ⟶ S) (x : Set I) : MatchingSquare (a.totalMap f) x where
  L := a.matchingCone x
  R' := (a.push f).matchingCone x
  matchMap := ⟨f.matching x, by
    change F.map (f.matching x) (F.map (R.toMatching x) _) =
      F.map (S.toMatching x) (F.map (f.app x) (a.get x))
    rw [← F.map_comp, f.toMatching_naturality, F.map_comp]⟩
  pb := PullbackCone.mk (W := ⟨_, F.map (f.relMatching x) (a.get x)⟩)
    ⟨pullback.fst _ _, by
      change F.map (pullback.fst _ _) (F.map (f.relMatching x) _) = _
      rw [← F.map_comp, f.relMatching_fst]; rfl⟩
    ⟨pullback.snd _ _, by
      change F.map (pullback.snd _ _) (F.map (f.relMatching x) _) = _
      rw [← F.map_comp, f.relMatching_snd]; rfl⟩
    (Total.hom_ext pullback.condition)
  relMatching := liftHom (f.relMatching x) (a.get x)
  match_leg p := Total.hom_ext (f.matching_leg p)
  fst := Total.hom_ext (f.relMatching_fst x)
  snd := Total.hom_ext (f.relMatching_snd x)

theorem post_relMatching_iff
    (G : F.Total ⥤ D) [G.Braided] (lim : DetectsLimits G)
    (f : R ⟶ S) (x : Set I) :
    W (G.map (liftHom (f.relMatching x) (a.get x))) ↔
      W (((post I G).map (a.totalMap f)).relMatching x) := by
  let c := a.matchingSquare f x
  let hpb : IsLimit (F.forget.mapCone c.pb) :=
    (c.pb.isLimitMapConeEquiv F.forget).symm
      (pullbackIsPullback (f.matching x) (S.toMatching x))
  exact c.over
    (lim _ (a.matchingConeLim x)).some
    (lim _ ((a.push f).matchingConeLim x)).some
    (lim _ hpb).some W

end LaxLabels.Input

/-- Transfer of root test through a factoring label. -/
theorem LaxLabels.Strong.transfer [Finite I]
    (h : F.Strong) (G : F.Total ⥤ D) [G.Braided] (lim : DetectsLimits G)
    (test : DetectsFromMatching W)
    (f : R ⟶ S)
    (gaps : ∀ s (x : F.obj (R.obj s)), W (G.map (liftHom (f.relMatching s) x)))
    (x : F.obj (R.obj Set.univ)) :
    W (G.map (liftHom (f.app Set.univ) x)) := by
  rw [← h.spread_univ x]
  exact test ((post I G).map ((h.spread x).totalMap f)) (fun s =>
    ((h.spread x).post_relMatching_iff G lim f s).mp (gaps s _))

end

end OAI.CategoryTheory.DG
