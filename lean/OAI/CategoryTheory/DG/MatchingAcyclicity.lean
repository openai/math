import OAI.CategoryTheory.DG.DGCat.TrivialFibration
import OAI.CategoryTheory.DG.DGModule.Yoneda
import OAI.CategoryTheory.DG.ExternalTensor
import OAI.CategoryTheory.DG.TensorInterval

/-!
Matching conditions for DG categories and their representations reduce to conditions on objects and
on complexes.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v v' v'' u u' u''
universe w

variable {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C]

set_option backward.isDefEq.respectTransparency false

omit [SymmetricCategory C] in
theorem TensorInterval.HomotopyChain.ho_eq [Relative C]
    {A : TensorInterval C} {X Y : C} {f g : X ⟶ Y}
    (path : A.HomotopyChain f g) (drop : WeakEq (A.drop ▷ X)) :
    ho f = ho g := by
  have hits : ho (A.endpoint false X) = ho (A.endpoint true X) := by
    have := drop.isIso
    rw [← cancel_mono (ho (A.drop ▷ X)), ← ho_comp, ← ho_comp, endpoint, endpoint]
    simp only [assoc, ← comp_whiskerRight, A.fac]
  induction path with
  | refl => rfl
  | tail p q ih =>
    obtain ⟨h, e, e'⟩ := q
    rw [ih, ← e, ← e', ho_comp, ho_comp, hits]

variable [Relative C] [HasCofFactorization C] [CofCategory C] [RelativeTensor C]
  [HasLimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} C]
  [∀ X : C, PreservesColimitsOfShape (Discrete Bool) (tensorRight X)]

theorem matchingAcyclicity_of_cofibrant
    (all : ∀ X : C, Cofibrant X)
    (tensor : ∀ X : C, cof C ≤ (cof C).inverseImage (tensorRight X))
    (split : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (g : Y ⟶ X),
      g ≫ f = 𝟙 _ → WeakEq f → trivialFib C f) :
    MatchingAcyclicity C := by
  let U (_ : Bool) := 𝟙_ C
  let m := (cof C).factorizationData (trivialFib C) (Sigma.desc (fun i => 𝟙 (U i)))
  let A : TensorInterval C := {
    obj := m.Z
    pt := fun i => Sigma.ι U i ≫ m.i
    drop := m.p
    fac := fun i => by rw [assoc, m.fac, Sigma.ι_comp_desc]
  }
  refine matchingAcyclicity_iff_detectsTrivialFib.mpr (TensorInterval.MatchingLiftingCriterion.detectsTrivialFib
      (A := A) ⟨?_, ?_, ?_⟩)
  · intro X Y f hf
    have : HasLiftingProperty (initial.to Y) f := (all Y) _ hf
    let sq : CommSq (initial.to X) (initial.to Y) f (𝟙 Y) :=
      ⟨initial.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩

  · intro X Y Z q hq f g e
    let t : Cofan (fun _ : Bool => 𝟙_ C ⊗ X) :=
      Cofan.mk _ (fun i => (Sigma.ι U i) ▷ X)
    let h : IsColimit t :=
      Cofan.isColimitMapCoconeEquiv (tensorRight X) U _
        (isColimitOfPreserves _ (colimit.isColimit _))
    let k := Cofan.IsColimit.desc h (fun i => (λ_ X).hom ≫ f i)
    have kfac (i) : t.inj i ≫ k = (λ_ X).hom ≫ f i :=
      Cofan.IsColimit.fac _ _ _
    have hit (i) : A.endpoint i X = (λ_ X).inv ≫ t.inj i ≫ m.i ▷ X := by
      change (λ_ X).inv ≫ (_ ≫ m.i) ▷ X = _
      rw [comp_whiskerRight]; rfl
    have : HasLiftingProperty (m.i ▷ X) q := tensor X _ m.hi q hq
    have sq : CommSq k (m.i ▷ X) q g := by
      constructor
      apply Cofan.IsColimit.hom_ext h
      intro i
      erw [← assoc, kfac, assoc, e, hit, assoc, Iso.hom_inv_id_assoc, assoc]
    refine ⟨sq.lift, fun i => ?_, sq.fac_right⟩
    erw [hit, assoc, assoc, sq.fac_left, kfac, Iso.inv_hom_id_assoc]
  · intro X Y f g hg path
    refine split f g hg (CofCategory.sat f ⟨ho g, ?_, ?_⟩)
    · rw [← ho_comp, ← path.ho_eq ((trivialFib_weakEq m.hp).whiskerRight X), ho_id]
    · rw [← ho_comp, hg, ho_id]

open OAI.Algebra.BigradedComplex BigradedDG

instance : MatchingAcyclicity Cochain := by
  apply matchingAcyclicity_of_cofibrant Chains.cofibrant
  · intro X Y Z f hf
    have := (Chains.cof_iff f).mp hf
    exact (Chains.cof_iff ((tensorRight X).map f)).mpr inferInstance
  · intro X Y f g hg wf
    exact (Chains.trivialFib_iff f).mpr ⟨epi_of_epi_fac hg, wf⟩

end

end OAI.CategoryTheory.DG

/-! Root test for a category of representations over variable base. -/

namespace OAI.CategoryTheory.DG.TotalRepOver

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat DGModule

universe v u
variable {D : Type u} [Category.{v} D] {Q : D ⥤ DG.DGCat}
  {X Y Z : TotalRepOver Q}

private abbrev mapPoint (f : X ⟶ Y) (x : X.FiberPoint) : Y.FiberPoint :=
  Y.rep.fiber ((Q.map f.base).obj x.obj)

private theorem lands {f : X ⟶ Y} {x y φ} (h : Sends f x y φ) :
    mapPoint f x = y :=
  Fiber.ext (MapsFiber.idx h)

variable [MonoidalCategory D] [SymmetricCategory D] [Q.Braided]

variable (Q) in
def fiberPoints : LaxLabels (TotalRepOver Q) where
  obj X := X.FiberPoint
  map := mapPoint
  map_id x := lands (sends_id x)
  map_comp f g x := by
    obtain ⟨y, _, h⟩ := sends_exists f x
    obtain ⟨z, _, k⟩ := sends_exists g y
    rw [lands h, lands k]
    exact lands (h.comp k)
  unit := unitPoint Q
  pair := pair
  map_tensor f g x y := by
    obtain ⟨_, _, h⟩ := sends_exists f x
    obtain ⟨_, _, k⟩ := sends_exists g y
    rw [lands h, lands k]
    exact lands (h.tensor k)
  assoc x y z := lands (sends_reassoc x y z)
  left x := lands (sends_leftUnitHom x)
  right x := lands (sends_rightUnitHom x)
  flip x y := lands (sends_swap x y)

variable (Q) in
theorem fiberPoints_strong : (fiberPoints Q).Strong where
  unit _ := eq_unitPoint _
  pair X Y := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ e
      change pair x y = pair x' y' at e
      have h : x.externalTensor y = x'.externalTensor y' := by rw [← tensor_push, ← tensor_push, e]
      have hi : (x.obj, y.obj) = (x'.obj, y'.obj) := congrArg DGModule.Fiber.obj h
      exact Prod.ext (Fiber.ext (Prod.mk.inj hi).1) (Fiber.ext (Prod.mk.inj hi).2)
    · intro z
      obtain ⟨x, y, e⟩ := pair_surj z
      exact ⟨(x, y), e⟩

abbrev WithFiber (Q : D ⥤ DG.DGCat) [Q.Braided] := (fiberPoints Q).Total

variable {L M N : WithFiber Q}

private theorem exists_fiber_map (f : L ⟶ M) :
    ∃ φ, Sends f.base L.label M.label φ := by
  obtain ⟨y, _, h⟩ := sends_exists f.base L.label
  have e : y = M.label := (lands h).symm.trans f.comm
  subst y
  exact ⟨_, h⟩

private theorem unique {f : L ⟶ M} {φ}
    (h : Sends f.base L.label M.label φ) :
    (exists_fiber_map f).choose = φ :=
  eq_of_heq ((MapsFiber.arrow (exists_fiber_map f).choose_spec).symm.trans (MapsFiber.arrow h))

variable (Q) in
def fiberChain : WithFiber Q ⥤ Cochain where
  obj L := L.label.complex
  map f := (exists_fiber_map f).choose
  map_id L := unique (sends_id L.label)
  map_comp f g := unique ((exists_fiber_map f).choose_spec.comp (exists_fiber_map g).choose_spec)

theorem sends_fiberChain (f : L ⟶ M) :
    Sends f.base L.label M.label ((fiberChain Q).map f) :=
  (exists_fiber_map f).choose_spec

theorem fiberChain_eq {f : L ⟶ M} {φ}
    (h : Sends f.base L.label M.label φ) :
    (fiberChain Q).map f = φ :=
  unique h

theorem fiberChain_right (f : L ⟶ M) (N : WithFiber Q) :
    (fiberChain Q).map (f ▷ N) = (fiberChain Q).map f ▷ (fiberChain Q).obj N :=
  fiberChain_eq ((sends_fiberChain f).right N.label)

theorem fiberChain_left (f : L ⟶ M) (N : WithFiber Q) :
    (fiberChain Q).map (N ◁ f) = (fiberChain Q).obj N ◁ (fiberChain Q).map f :=
  fiberChain_eq ((sends_fiberChain f).left N.label)

theorem fiberChain_assoc (L M N : WithFiber Q) :
    (fiberChain Q).map (α_ L M N).hom =
      (α_ ((fiberChain Q).obj L) ((fiberChain Q).obj M) ((fiberChain Q).obj N)).hom :=
  fiberChain_eq (sends_reassoc L.label M.label N.label)

theorem fiberChain_leftUnitHom (L : WithFiber Q) :
    (fiberChain Q).map (λ_ L).hom = (λ_ ((fiberChain Q).obj L)).hom :=
  fiberChain_eq (sends_leftUnitHom L.label)

theorem fiberChain_rightUnitHom (L : WithFiber Q) :
    (fiberChain Q).map (ρ_ L).hom = (ρ_ ((fiberChain Q).obj L)).hom :=
  fiberChain_eq (sends_rightUnitHom L.label)

instance : (fiberChain Q).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := .refl _
    μIso := fun _ _ => .refl _
    μIso_hom_natural_left := fun f L => (fiberChain_right f L).symm
    μIso_hom_natural_right := fun L f => (fiberChain_left f L).symm
    associativity := by
      intro X Y Z
      rw [fiberChain_assoc]
      exact Functor.LaxMonoidal.associativity (𝟭 Cochain)
        ((fiberChain Q).obj X) ((fiberChain Q).obj Y) ((fiberChain Q).obj Z)
    left_unitality := by
      intro X
      rw [fiberChain_leftUnitHom]
      exact Functor.LaxMonoidal.left_unitality (𝟭 Cochain) ((fiberChain Q).obj X)
    right_unitality := by
      intro X
      rw [fiberChain_rightUnitHom]
      exact Functor.LaxMonoidal.right_unitality (𝟭 Cochain) ((fiberChain Q).obj X)
  }

theorem fiberChain_braid (L M : WithFiber Q) :
    (fiberChain Q).map (β_ L M).hom = (β_ ((fiberChain Q).obj L) ((fiberChain Q).obj M)).hom :=
  fiberChain_eq (sends_swap L.label M.label)

instance : (fiberChain Q).Braided where
  braided X Y := fiberChain_braid X Y

namespace FreeAtPoint

variable {b : D} {i : (Q.obj b).Obj} {A : Cochain}

def freeAtPoint (i : (Q.obj b).Obj) (A : Cochain) : WithFiber Q :=
  ⟨⟨b, (DGModule.free i).obj A⟩, ((DGModule.free i).obj A).fiber i⟩

def read (f : freeAtPoint i A ⟶ L) : A ⟶ (fiberChain Q).obj L :=
  (freeAdj i).unit.app A ≫ (fiberChain Q).map f

@[reassoc]
theorem read_comp (f : freeAtPoint i A ⟶ L) (g : L ⟶ M) :
    read (f ≫ g) = read f ≫ (fiberChain Q).map g := by
  rw [read, read, (fiberChain Q).map_comp, Category.assoc]

theorem read_index (f : freeAtPoint i A ⟶ L) :
    (Q.map f.base.base).obj i = L.label.obj :=
  congrArg DGModule.Fiber.obj f.comm

theorem read_fiberPoint {j : (Q.obj Y.base).Obj}
    (f : freeAtPoint i A ⟶ (⟨Y, Y.rep.fiber j⟩ : WithFiber Q))
    (hj : j = (Q.map f.base.base).obj i) :
    HEq (read f) ((freeAdj i).homEquiv A _ f.base.hom) := by
  rcases f with ⟨⟨p, k⟩, h⟩
  change b ⟶ Y.base at p
  change j = (Q.map p).obj i at hj
  subst j
  let f : freeAtPoint i A ⟶ (⟨Y, Y.rep.fiber _⟩ : WithFiber Q) := ⟨⟨p, k⟩, h⟩
  have e : (fiberChain Q).map f = k.app i :=
    fiberChain_eq (mapsFiber_fiber _ _)
  change HEq (read f) _
  rw [read, e]
  exact HEq.rfl

theorem read_ext (f g : freeAtPoint i A ⟶ L)
    (base : f.base.base = g.base.base) (h : read f = read g) : f = g := by
  rcases L with ⟨Y, y⟩
  cases y using DGModule.Fiber.ind with
  | dot j =>
    have k := (read_fiberPoint f (read_index f).symm).symm.trans
      ((heq_of_eq h).trans (read_fiberPoint g (read_index g).symm))
    rcases f with ⟨⟨p, r⟩, _⟩
    rcases g with ⟨⟨q, s⟩, _⟩
    change p = q at base
    subst q
    have : r = s := ((freeAdj i).homEquiv A _).injective (eq_of_heq k)
    subst s
    rfl

theorem write (p : b ⟶ L.base.base) (h : (Q.map p).obj i = L.label.obj)
    (φ : A ⟶ (fiberChain Q).obj L) :
    ∃ f : freeAtPoint i A ⟶ L, f.base.base = p ∧ read f = φ := by
  rcases L with ⟨Y, y⟩
  cases y using DGModule.Fiber.ind with
  | dot j =>
    change b ⟶ Y.base at p
    change (Q.map p).obj i = j at h
    subst j
    let f : freeAtPoint i A ⟶ (⟨Y, Y.rep.fiber ((Q.map p).obj i)⟩ : WithFiber Q) :=
      ⟨⟨p, ((freeAdj i).homEquiv A (restrict (Q.map p) Y.rep)).symm φ⟩, rfl⟩
    exact ⟨f, rfl, (eq_of_heq (read_fiberPoint f rfl)).trans
      (((freeAdj i).homEquiv A (restrict (Q.map p) Y.rep)).apply_symm_apply φ)⟩

variable {J : Type} [SmallCategory J] {K : J ⥤ WithFiber Q}
    [PreservesLimitsOfSize.{0, 0} (π Q)]

private theorem existsUnique_lift (c : Cone K) (hc : IsLimit ((fiberPoints Q).forget.mapCone c))
    (s : Cone (K ⋙ fiberChain Q)) :
    ∃ m : s.pt ⟶ (fiberChain Q).obj c.pt,
      (∀ j, m ≫ (fiberChain Q).map (c.π.app j) = s.π.app j) ∧
      ∀ m' : s.pt ⟶ (fiberChain Q).obj c.pt,
        (∀ j, m' ≫ (fiberChain Q).map (c.π.app j) = s.π.app j) → m' = m := by
  let V := freeAtPoint c.pt.label.obj s.pt
  choose z zb zr using (fun j => write (L := K.obj j)
    (i := c.pt.label.obj) (c.π.app j).base.base
    (congrArg DGModule.Fiber.obj (c.π.app j).comm) (s.π.app j))
  have zn {j k} (p : j ⟶ k) : z j ≫ K.map p = z k := by
    apply read_ext
    · change (z j).base.base ≫ _ = _
      rw [zb, zb]
      exact congrArg (fun f => f.base.base) (c.w p)
    · rw [read_comp, zr, zr]
      exact s.w p
  let sc : Cone (K ⋙ (fiberPoints Q).forget) := {
    pt := V.base
    π := {
      app := fun j => (z j).base
      naturality := fun j k p => by
        erw [Functor.const_obj_map, id_comp]
        exact (congrArg (fun f => f.base) (zn p)).symm
    }
  }
  let t : V.base ⟶ c.pt.base := hc.lift sc
  have tf (j) : t ≫ (c.π.app j).base = (z j).base := hc.fac sc j
  have tb : t.base = 𝟙 c.pt.base.base := by
    apply (isLimitOfPreserves (π Q) hc).hom_ext
    intro j
    erw [id_comp]
    exact (congrArg Hom.base (tf j)).trans (zb j)

  let u : V ⟶ c.pt :=
    ⟨t, Fiber.ext (by
      change (Q.map t.base).obj c.pt.label.obj = _
      erw [tb, Q.map_id]; rfl)⟩
  have uf (j) : u ≫ c.π.app j = z j :=
    LaxLabels.Total.hom_ext (tf j)
  refine ⟨read u, fun j => ?_, fun m hm => ?_⟩
  · rw [← read_comp, uf, zr]
  obtain ⟨u', ub', ur'⟩ := write (L := c.pt) (i := c.pt.label.obj) (𝟙 _)
    (by rw [Q.map_id]; rfl) m
  have uf' (j) : u' ≫ c.π.app j = z j := by
    apply read_ext
    · change u'.base.base ≫ _ = _
      erw [ub', zb, id_comp]
    · rw [read_comp, ur', zr, hm]
  have eu : u' = u := by
    apply LaxLabels.Total.hom_ext
    apply hc.hom_ext
    exact fun j => congrArg (fun f => f.base) ((uf' j).trans (uf j).symm)
  exact ur'.symm.trans (congrArg read eu)

end FreeAtPoint

variable (Q) [PreservesLimitsOfSize.{0, 0} (π Q)]

theorem fiberChain_reads : LaxLabels.DetectsLimits (fiberChain Q) := by
  intro J _ K c hc
  choose lift fac uniq using FreeAtPoint.existsUnique_lift c hc
  exact ⟨⟨lift, fac, uniq⟩⟩

variable [HasLimitsOfSize.{0, 0} D] [HasCofFactorization D] [MatchingAcyclicity D]
  [HasLimitsOfSize.{0, 0} (TotalRepOver Q)] [HasCofFactorization (TotalRepOver Q)]

attribute [local instance] SubsetDiagram.trivialFib_mul

theorem matchingAcyclicity
    (tf : ∀ ⦃X Y : TotalRepOver Q⦄ (f : X ⟶ Y),
      trivialFib _ f ↔ trivialFib D f.base ∧ ∀ i, trivialFib Cochain (f.app i)) :
    MatchingAcyclicity (TotalRepOver Q) := by
  have test {X Y : TotalRepOver Q} (f : X ⟶ Y) :
      (∀ i, trivialFib Cochain (f.app i)) ↔
        ∀ x : (fiberPoints Q).obj X, trivialFib Cochain ((fiberChain Q).map (LaxLabels.liftHom f x)) := by
    have e (i) :
        (fiberChain Q).map (LaxLabels.liftHom (F := fiberPoints Q) f (X.rep.fiber i)) = f.app i :=
      fiberChain_eq (mapsFiber_fiber _ _)
    constructor
    · intro h x
      cases x using DGModule.Fiber.ind with
      | dot i =>
        rw [e]
        exact h i
    · intro h i
      rw [← e]
      exact h _
  rw [matchingAcyclicity_iff_detectsTrivialFib]
  intro I _ R S f h
  rw [tf, test]
  constructor
  · exact MatchingAcyclicity.detectsTrivialFib.transfer (π Q) f (fun s => ((tf _).mp (h s)).1)
  · exact (fiberPoints_strong Q).transfer (fiberChain Q) (fiberChain_reads Q)
      MatchingAcyclicity.detectsTrivialFib f
      (fun s => (test _).mp ((tf _).mp (h s)).2)

end

end OAI.CategoryTheory.DG.TotalRepOver

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

universe u

theorem epi_of_matchingEpi : DetectsFromMatching (MorphismProperty.epimorphisms (Type u)) := by
  intro I _ R S f h
  have s : ∀ x, ∃ g, g ≫ f.relMatching x = 𝟙 _ := by
    intro x
    choose g hg using (epi_iff_surjective _).mp (h x)
    exact ⟨↾g, ConcreteCategory.hom_ext _ _ hg⟩
  obtain ⟨t, ht⟩ := detectsFromMatching_splitEpi f s
  exact epi_of_epi_fac ht

namespace DGCat

abbrev objsMonoidal : objs.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := .refl _
    μIso := fun _ _ => .refl _
    μIso_hom_natural_left := fun _ _ => rfl
    μIso_hom_natural_right := fun _ _ => rfl
    associativity := fun _ _ _ => rfl
    left_unitality := fun _ => rfl
    right_unitality := fun _ => rfl
  }

attribute [local instance] objsMonoidal

abbrev objsBraided : objs.Braided where
  braided _ _ := rfl

attribute [local instance] objsBraided

def objectPairs : LaxLabels DG.DGCat where
  obj A := A.Obj × A.Obj
  map f x := (f.obj x.1, f.obj x.2)
  map_id _ := rfl
  map_comp _ _ _ := rfl
  unit := ((), ())
  pair x y := ((x.1, y.1), (x.2, y.2))
  map_tensor _ _ _ _ := rfl
  assoc _ _ _ := rfl
  left _ := rfl
  right _ := rfl
  flip _ _ := rfl

theorem objectPairs_strong : objectPairs.Strong where
  unit _ := rfl
  pair _ _ := (Equiv.prodProdProdComm ..).bijective

private abbrev map_fst {X Y : objectPairs.Total} (f : X ⟶ Y) :
    f.base.obj X.label.1 = Y.label.1 := congrArg Prod.fst f.comm

private abbrev map_snd {X Y : objectPairs.Total} (f : X ⟶ Y) :
    f.base.obj X.label.2 = Y.label.2 := congrArg Prod.snd f.comm

/-- Fiber of morphisms. -/
def homFunctor : objectPairs.Total ⥤ Cochain where
  obj X := X.base.homComplex X.label.1 X.label.2
  map f := on f.base (map_fst f) (map_snd f)
  map_id _ := rfl
  map_comp _ _ := (on_comp ..).symm

theorem homFunctor_tensor {X Y U V : objectPairs.Total} (f : X ⟶ Y) (g : U ⟶ V) :
    homFunctor.map (f ⊗ₘ g) = homFunctor.map f ⊗ₘ homFunctor.map g :=
  on_tensor _ _ (map_fst f) (map_snd f) (map_fst g) (map_snd g)

instance : homFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := .refl _
    μIso := fun _ _ => .refl _
    μIso_hom_natural_left := fun f Z => (homFunctor_tensor f (𝟙 Z)).symm
    μIso_hom_natural_right := fun Z f => (homFunctor_tensor (𝟙 Z) f).symm
    associativity := fun X Y Z =>
      Functor.LaxMonoidal.associativity (𝟭 Cochain)
        (homFunctor.obj X) (homFunctor.obj Y) (homFunctor.obj Z)
    left_unitality := fun X =>
      Functor.LaxMonoidal.left_unitality (𝟭 Cochain) (homFunctor.obj X)
    right_unitality := fun X =>
      Functor.LaxMonoidal.right_unitality (𝟭 Cochain) (homFunctor.obj X)
  }

instance : homFunctor.Braided where
  braided _ _ := CochainMap.eq_of_apply_eq (fun _ => rfl)

theorem homFunctor_mapsHomFiber : LaxLabels.DetectsLimits homFunctor := by
  intro J _ K c hc
  let x : Section (K ⋙ objectPairs.forget) :=
    ⟨fun j => (K.obj j).label.1, fun g => map_fst (K.map g)⟩
  let y : Section (K ⋙ objectPairs.forget) :=
    ⟨fun j => (K.obj j).label.2, fun g => map_snd (K.map g)⟩
  exact ⟨fiberLimit hc x y (a := c.pt.label.1) (b := c.pt.label.2)
    (fun j => map_fst (c.π.app j)) (fun j => map_snd (c.π.app j))⟩

attribute [local instance] SubsetDiagram.trivialFib_mul

theorem trivialFib_of_matching [HasLimitsOfSize.{0, 0} DG.DGCat] [HasCofFactorization DG.DGCat]
    (tf : ∀ ⦃A B : DG.DGCat⦄ (f : A ⟶ B),
      trivialFib DG.DGCat f ↔ Function.Surjective f.obj ∧ ∀ a b, trivialFib Cochain (f.map a b)) :
    MatchingAcyclicity DGCat := by
  rw [matchingAcyclicity_iff_detectsTrivialFib]
  intro I _ R S f h
  rw [tf]
  constructor
  · exact (epi_iff_surjective (objs.map (f.app Set.univ))).mp
      (epi_of_matchingEpi.transfer objs f (fun s =>
        (epi_iff_surjective _).mpr ((tf _).mp (h s)).1))
  intro a b
  exact objectPairs_strong.transfer homFunctor homFunctor_mapsHomFiber
    MatchingAcyclicity.detectsTrivialFib f
    (fun s x => ((tf _).mp (h s)).2 x.1 x.2) (a, b)

end DGCat

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

instance : MatchingAcyclicity DGCat :=
  DGCat.trivialFib_of_matching (fun _ _ f => DGCat.trivialFib_iff f)

end OAI.CategoryTheory.DG
