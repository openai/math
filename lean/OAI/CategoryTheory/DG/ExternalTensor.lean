import OAI.CategoryTheory.DG.DGModule.ExternalTensor

/-!
The external tensor product makes the category of DG modules over varying base objects symmetric
monoidal.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

namespace TotalRepOver

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal DGModule

universe v u
variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {Q : D ⥤ DG.DGCat} [Q.Monoidal]
  {X Y Z W : TotalRepOver Q}

def tensorObj (X Y : TotalRepOver Q) : TotalRepOver Q :=
  ⟨X.base ⊗ Y.base, restrict (δ Q _ _) (externalTensor X.rep Y.rep)⟩

def one (Q : D ⥤ DG.DGCat) [Q.Monoidal] : TotalRepOver Q :=
  ⟨𝟙_ D, restrict (η Q) scalar⟩

abbrev tensorView (X Y : TotalRepOver Q) :
    Reindexing (tensorObj X Y).rep (externalTensor X.rep Y.rep) :=
  ⟨(μIso Q _ _).symm, rfl⟩

abbrev oneView (Q : D ⥤ DG.DGCat) [Q.Monoidal] : Reindexing (one Q).rep scalar :=
  ⟨(εIso Q).symm, rfl⟩

def tensorMap (f : X ⟶ Y) (g : Z ⟶ W) : tensorObj X Z ⟶ tensorObj Y W where
  base := f.base ⊗ₘ g.base
  hom := Reindexing.transport (tensorView X Z) (tensorView Y W) (externalMapOver f.hom g.hom)
    (δ_natural Q f.base g.base).symm

abbrev pair (x : X.FiberPoint) (y : Y.FiberPoint) : (tensorObj X Y).FiberPoint :=
  ⟨OAI.CategoryTheory.DGCat.DGFunctor.obj (μ Q X.base Y.base) (x.obj, y.obj), x.complex ⊗ y.complex,
    (x.externalTensor y).eq.trans (congrArg (externalTensor X.rep Y.rep).C
      (congrArg (fun k => OAI.CategoryTheory.DGCat.DGFunctor.obj k (x.externalTensor y).obj) (μ_δ Q X.base Y.base).symm))⟩

lemma tensor_push (x : X.FiberPoint) (y : Y.FiberPoint) :
    (tensorView X Y).push (pair x y) = x.externalTensor y :=
  Fiber.ext (congrArg (fun k => OAI.CategoryTheory.DGCat.DGFunctor.obj k (x.externalTensor y).obj) (μ_δ Q X.base Y.base))

lemma pair_surj (z : (tensorObj X Y).FiberPoint) :
    ∃ (x : X.FiberPoint) (y : Y.FiberPoint), pair x y = z := by
  let i := OAI.CategoryTheory.DGCat.DGFunctor.obj (δ Q X.base Y.base) z.obj
  exact ⟨X.rep.fiber i.1, Y.rep.fiber i.2,
    Fiber.ext (congrArg (fun k => OAI.CategoryTheory.DGCat.DGFunctor.obj k z.obj) (δ_μ Q X.base Y.base))⟩

abbrev unitPoint (Q : D ⥤ DG.DGCat) [Q.Monoidal] : (one Q).FiberPoint :=
  ⟨OAI.CategoryTheory.DGCat.DGFunctor.obj (ε Q) (), 𝟙_ Cochain, rfl⟩

lemma one_push : (oneView Q).push (unitPoint Q) = unitFiber := Fiber.ext rfl

lemma eq_unitPoint (z : (one Q).FiberPoint) : z = unitPoint Q :=
  Fiber.ext ((oneView Q).idx_injective rfl)

lemma Sends.tensor {f : X ⟶ Y} {g : Z ⟶ W} {x y z w φ ψ}
    (s : Sends f x y φ) (t : Sends g z w ψ) :
    Sends (tensorMap f g) (pair x z) (pair y w) (φ ⊗ₘ ψ) :=
  Reindexing.mapsFiber_transport _ _ _ (δ_natural Q f.base g.base).symm
    ((MapsFiber.externalTensor s t).congr (tensor_push ..).symm (tensor_push ..).symm HEq.rfl)

abbrev onLeft {A : DG.DGCat} {M : DGModule A} (V : Reindexing X.rep M) (Y : TotalRepOver Q) :
    Reindexing (tensorObj X Y).rep (externalTensor M Y.rep) where
  idx := (μIso Q _ _).symm ≪≫ whiskerRightIso V.idx _
  eq := congrArg (restrict (δ Q X.base Y.base))
    ((congrArg (fun N => externalTensor N Y.rep) V.eq).trans (externalTensor_restrict _ (𝟙 _) _ _))

abbrev onRight {A : DG.DGCat} {N : DGModule A} (X : TotalRepOver Q) (V : Reindexing Y.rep N) :
    Reindexing (tensorObj X Y).rep (externalTensor X.rep N) where
  idx := (μIso Q _ _).symm ≪≫ whiskerLeftIso _ V.idx
  eq := congrArg (restrict (δ Q X.base Y.base))
    ((congrArg (externalTensor X.rep) V.eq).trans (externalTensor_restrict (𝟙 _) _ _ _))

lemma push_left {A : DG.DGCat} {M : DGModule A} {V : Reindexing X.rep M}
    {x : X.FiberPoint} {u : M.Fiber} (e : V.push x = u) (y : Y.FiberPoint) :
    (onLeft V Y).push (pair x y) = u.externalTensor y := by
  subst u
  let f := OAI.CategoryTheory.DGCat.DGFunctor.obj (V.idx.hom ▷ Q.obj Y.base)
  exact Fiber.ext (congrArg f (congrArg Fiber.obj (tensor_push x y)))

lemma push_right {A : DG.DGCat} {M : DGModule A} {V : Reindexing Y.rep M}
    (x : X.FiberPoint) {y : Y.FiberPoint} {u : M.Fiber} (e : V.push y = u) :
    (onRight X V).push (pair x y) = x.externalTensor u := by
  subst u
  let f := OAI.CategoryTheory.DGCat.DGFunctor.obj (Q.obj X.base ◁ V.idx.hom)
  exact Fiber.ext (congrArg f (congrArg Fiber.obj (tensor_push x y)))

end TotalRepOver

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

namespace TotalRepOver

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal DGModule

universe v u
variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {Q : D ⥤ DG.DGCat} [Q.Monoidal]
  {X Y Z W : TotalRepOver Q}

section
omit [MonoidalCategory D] [Q.Monoidal]

variable {A B : DG.DGCat} {M : DGModule A} {N : DGModule B}
    (U : Reindexing X.rep M) (V : Reindexing Y.rep N)
    (b : X.base ⟶ Y.base) {p : A ⟶ B} (h : M ⟶ restrict p N)
    (e : Q.map b ≫ V.idx.hom = U.idx.hom ≫ p)

abbrev viewed : X ⟶ Y :=
  ⟨b, U.transport V h e⟩

lemma sends_viewed {x : X.FiberPoint} {y : Y.FiberPoint} {φ : x.complex ⟶ y.complex}
    (s : MapsFiber h (U.push x) (V.push y) φ) :
    Sends (viewed U V b h e) x y φ :=
  Reindexing.mapsFiber_transport U V h e s

end

variable (X Y Z)

def reassoc :
    tensorObj (tensorObj X Y) Z ⟶ tensorObj X (tensorObj Y Z) :=
  viewed (onLeft (tensorView X Y) Z) (onRight X (tensorView Y Z))
    (α_ X.base Y.base Z.base).hom (DGModule.assoc _ _ _)
    (Functor.OplaxMonoidal.associativity Q X.base Y.base Z.base).symm

lemma sends_reassoc {X Y Z : TotalRepOver Q} (x : X.FiberPoint) (y : Y.FiberPoint)
    (z : Z.FiberPoint) :
    Sends (reassoc X Y Z) (pair (pair x y) z) (pair x (pair y z))
      (α_ x.complex y.complex z.complex).hom := by
  unfold reassoc
  apply sends_viewed
  exact (mapsFiber_assoc x y z).congr
    (push_left (tensor_push x y) z).symm
    (push_right x (tensor_push y z)).symm HEq.rfl

def reassocInv :
    tensorObj X (tensorObj Y Z) ⟶ tensorObj (tensorObj X Y) Z :=
  viewed (onRight X (tensorView Y Z)) (onLeft (tensorView X Y) Z)
    (α_ X.base Y.base Z.base).inv (DGModule.assocInv _ _ _)
    (Functor.OplaxMonoidal.associativity_inv Q X.base Y.base Z.base).symm

lemma sends_reassocInv {X Y Z : TotalRepOver Q} (x : X.FiberPoint) (y : Y.FiberPoint)
    (z : Z.FiberPoint) :
    Sends (reassocInv X Y Z) (pair x (pair y z)) (pair (pair x y) z)
      (α_ x.complex y.complex z.complex).inv := by
  unfold reassocInv
  apply sends_viewed
  exact (mapsFiber_assocInv x y z).congr
    (push_right x (tensor_push y z)).symm
    (push_left (tensor_push x y) z).symm HEq.rfl

def leftUnitHom : tensorObj (one Q) X ⟶ X :=
  viewed (onLeft (oneView Q) X) (.refl _)
    (λ_ X.base).hom (DGModule.left _)
    (Functor.OplaxMonoidal.left_unitality_hom Q X.base).symm

lemma sends_leftUnitHom {X : TotalRepOver Q} (x : X.FiberPoint) :
    Sends (leftUnitHom X) (pair (unitPoint Q) x) x (λ_ x.complex).hom := by
  unfold leftUnitHom
  apply sends_viewed
  exact (mapsFiber_left x).congr (push_left one_push x).symm (Fiber.ext rfl) HEq.rfl

def leftUnitInv : X ⟶ tensorObj (one Q) X :=
  viewed (.refl _) (onLeft (oneView Q) X)
    (λ_ X.base).inv (DGModule.leftInv _)
    (Functor.OplaxMonoidal.left_unitality Q X.base).symm

lemma sends_leftUnitInv {X : TotalRepOver Q} (x : X.FiberPoint) :
    Sends (leftUnitInv X) x (pair (unitPoint Q) x) (λ_ x.complex).inv := by
  unfold leftUnitInv
  apply sends_viewed
  exact (mapsFiber_leftInv x).congr (Fiber.ext rfl) (push_left one_push x).symm HEq.rfl

def rightUnitHom : tensorObj X (one Q) ⟶ X :=
  viewed (onRight X (oneView Q)) (.refl _)
    (ρ_ X.base).hom (DGModule.right _)
    (Functor.OplaxMonoidal.right_unitality_hom Q X.base).symm

lemma sends_rightUnitHom {X : TotalRepOver Q} (x : X.FiberPoint) :
    Sends (rightUnitHom X) (pair x (unitPoint Q)) x (ρ_ x.complex).hom := by
  unfold rightUnitHom
  apply sends_viewed
  exact (mapsFiber_right x).congr (push_right x one_push).symm (Fiber.ext rfl) HEq.rfl

def rightUnitInv : X ⟶ tensorObj X (one Q) :=
  viewed (.refl _) (onRight X (oneView Q))
    (ρ_ X.base).inv (DGModule.rightInv _)
    (Functor.OplaxMonoidal.right_unitality Q X.base).symm

lemma sends_rightUnitInv {X : TotalRepOver Q} (x : X.FiberPoint) :
    Sends (rightUnitInv X) x (pair x (unitPoint Q)) (ρ_ x.complex).inv := by
  unfold rightUnitInv
  apply sends_viewed
  exact (mapsFiber_rightInv x).congr (Fiber.ext rfl) (push_right x one_push).symm HEq.rfl

end TotalRepOver

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

namespace TotalRepOver

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal DGModule

universe v u
variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {Q : D ⥤ DG.DGCat} [Q.Monoidal]
  {X Y Z W : TotalRepOver Q}

def associator (X Y Z : TotalRepOver Q) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) where
  hom := reassoc X Y Z
  inv := reassocInv X Y Z
  hom_inv_id := by
    apply fiberPoint_ext (α_ X.base Y.base Z.base).hom_inv_id
    intro p
    obtain ⟨xy, z, rfl⟩ := pair_surj p
    obtain ⟨x, y, rfl⟩ := pair_surj xy
    exact agree ((sends_reassoc x y z).comp (sends_reassocInv x y z)) (sends_id _)
      (α_ x.complex y.complex z.complex).hom_inv_id
  inv_hom_id := by
    apply fiberPoint_ext (α_ X.base Y.base Z.base).inv_hom_id
    intro p
    obtain ⟨x, yz, rfl⟩ := pair_surj p
    obtain ⟨y, z, rfl⟩ := pair_surj yz
    exact agree ((sends_reassocInv x y z).comp (sends_reassoc x y z)) (sends_id _)
      (α_ x.complex y.complex z.complex).inv_hom_id

def unitorLeft (X : TotalRepOver Q) : tensorObj (one Q) X ≅ X where
  hom := leftUnitHom X
  inv := leftUnitInv X
  hom_inv_id := by
    apply fiberPoint_ext (λ_ X.base).hom_inv_id
    intro p
    obtain ⟨u, x, rfl⟩ := pair_surj p
    rw [eq_unitPoint u]
    exact agree ((sends_leftUnitHom x).comp (sends_leftUnitInv x))
      (sends_id _) (λ_ x.complex).hom_inv_id
  inv_hom_id := by
    apply fiberPoint_ext (λ_ X.base).inv_hom_id
    intro x
    exact agree ((sends_leftUnitInv x).comp (sends_leftUnitHom x))
      (sends_id _) (λ_ x.complex).inv_hom_id

def unitorRight (X : TotalRepOver Q) : tensorObj X (one Q) ≅ X where
  hom := rightUnitHom X
  inv := rightUnitInv X
  hom_inv_id := by
    apply fiberPoint_ext (ρ_ X.base).hom_inv_id
    intro p
    obtain ⟨x, u, rfl⟩ := pair_surj p
    rw [eq_unitPoint u]
    exact agree ((sends_rightUnitHom x).comp (sends_rightUnitInv x))
      (sends_id _) (ρ_ x.complex).hom_inv_id
  inv_hom_id := by
    apply fiberPoint_ext (ρ_ X.base).inv_hom_id
    intro x
    exact agree ((sends_rightUnitInv x).comp (sends_rightUnitHom x))
      (sends_id _) (ρ_ x.complex).inv_hom_id

def rebase (f : X ⟶ Y) {b : X.base ⟶ Y.base} (e : f.base = b) : X ⟶ Y :=
  ⟨b, overCast (congrArg Q.map e) f.hom⟩

omit [MonoidalCategory D] [Q.Monoidal] in
lemma rebase_eq (f : X ⟶ Y) {b : X.base ⟶ Y.base} (e : f.base = b) :
    rebase f e = f := by cases e; rfl

instance : MonoidalCategoryStruct (TotalRepOver Q) where
  tensorObj := tensorObj
  tensorHom := tensorMap
  tensorUnit := one Q
  whiskerLeft X _ _ f := rebase (tensorMap (𝟙 X) f) (id_tensorHom _ _)
  whiskerRight f Y := rebase (tensorMap f (𝟙 Y)) (tensorHom_id _ _)
  associator := associator
  leftUnitor := unitorLeft
  rightUnitor := unitorRight

lemma Sends.left {f : X ⟶ Y} {x y φ} (s : Sends f x y φ) (z : Z.FiberPoint) :
    Sends (Z ◁ f) (pair z x) (pair z y) (z.complex ◁ φ) := by
  rw [show Z ◁ f = tensorMap (𝟙 Z) f from rebase_eq _ (id_tensorHom _ _)]
  exact (sends_id z).tensor s

lemma Sends.right {f : X ⟶ Y} {x y φ} (s : Sends f x y φ) (z : Z.FiberPoint) :
    Sends (f ▷ Z) (pair x z) (pair y z) (φ ▷ z.complex) := by
  rw [show f ▷ Z = tensorMap f (𝟙 Z) from rebase_eq _ (tensorHom_id _ _)]
  exact s.tensor (sends_id z)

instance : MonoidalCategory (TotalRepOver Q) where
  tensorHom_def f g := by
    apply fiberPoint_ext (tensorHom_def f.base g.base)
    intro p
    obtain ⟨x, y, rfl⟩ := pair_surj p
    obtain ⟨x', a, s⟩ := sends_exists f x
    obtain ⟨y', b, t⟩ := sends_exists g y
    exact agree (s.tensor t) ((s.right y).comp (t.left x')) (tensorHom_def a b)
  id_tensorHom_id X Y := by
    apply fiberPoint_ext (id_tensorHom_id X.base Y.base)
    intro p
    obtain ⟨x, y, rfl⟩ := pair_surj p
    exact agree ((sends_id x).tensor (sends_id y)) (sends_id _)
      (id_tensorHom_id x.complex y.complex)
  tensorHom_comp_tensorHom f g f' g' := by
    apply fiberPoint_ext (tensorHom_comp_tensorHom f.base g.base f'.base g'.base)
    intro p
    obtain ⟨x, y, rfl⟩ := pair_surj p
    obtain ⟨x', a, s⟩ := sends_exists f x
    obtain ⟨y', b, t⟩ := sends_exists g y
    obtain ⟨_, a', s'⟩ := sends_exists f' x'
    obtain ⟨_, b', t'⟩ := sends_exists g' y'
    exact agree ((s.tensor t).comp (s'.tensor t'))
      ((s.comp s').tensor (t.comp t'))
      (tensorHom_comp_tensorHom a b a' b')
  whiskerLeft_id X Y := by
    apply fiberPoint_ext (whiskerLeft_id X.base Y.base)
    intro p
    obtain ⟨x, y, rfl⟩ := pair_surj p
    exact agree ((sends_id y).left x) (sends_id _) (whiskerLeft_id x.complex y.complex)
  id_whiskerRight X Y := by
    apply fiberPoint_ext (id_whiskerRight X.base Y.base)
    intro p
    obtain ⟨x, y, rfl⟩ := pair_surj p
    exact agree ((sends_id x).right y) (sends_id _) (id_whiskerRight x.complex y.complex)
  associator_naturality f g h := by
    apply fiberPoint_ext (associator_naturality f.base g.base h.base)
    intro p
    obtain ⟨xy, z, rfl⟩ := pair_surj p
    obtain ⟨x, y, rfl⟩ := pair_surj xy
    obtain ⟨_, a, s⟩ := sends_exists f x
    obtain ⟨_, b, t⟩ := sends_exists g y
    obtain ⟨_, c, u⟩ := sends_exists h z
    exact agree (((s.tensor t).tensor u).comp (sends_reassoc ..))
      ((sends_reassoc x y z).comp (s.tensor (t.tensor u)))
      (associator_naturality a b c)
  leftUnitor_naturality f := by
    apply fiberPoint_ext (leftUnitor_naturality f.base)
    intro p
    obtain ⟨u, x, rfl⟩ := pair_surj p
    rw [eq_unitPoint u]
    obtain ⟨_, a, s⟩ := sends_exists f x
    exact agree ((s.left _).comp (sends_leftUnitHom _))
      ((sends_leftUnitHom x).comp s)
      (leftUnitor_naturality a)
  rightUnitor_naturality f := by
    apply fiberPoint_ext (rightUnitor_naturality f.base)
    intro p
    obtain ⟨x, u, rfl⟩ := pair_surj p
    rw [eq_unitPoint u]
    obtain ⟨_, a, s⟩ := sends_exists f x
    exact agree ((s.right _).comp (sends_rightUnitHom _))
      ((sends_rightUnitHom x).comp s)
      (rightUnitor_naturality a)
  pentagon W X Y Z := by
    apply fiberPoint_ext (pentagon W.base X.base Y.base Z.base)
    intro p
    obtain ⟨wxy, z, rfl⟩ := pair_surj p
    obtain ⟨wx, y, rfl⟩ := pair_surj wxy
    obtain ⟨w, x, rfl⟩ := pair_surj wx
    exact agree
      (((sends_reassoc w x y).right z).comp ((sends_reassoc ..).comp
        ((sends_reassoc x y z).left w)))
      ((sends_reassoc (pair w x) y z).comp (sends_reassoc w x (pair y z)))
      (pentagon w.complex x.complex y.complex z.complex)
  triangle X Y := by
    apply fiberPoint_ext (triangle X.base Y.base)
    intro p
    obtain ⟨xu, y, rfl⟩ := pair_surj p
    obtain ⟨x, u, rfl⟩ := pair_surj xu
    rw [eq_unitPoint u]
    exact agree
      ((sends_reassoc x (unitPoint Q) y).comp ((sends_leftUnitHom y).left x))
      ((sends_rightUnitHom x).right y)
      (triangle x.complex y.complex)

def coreπ (Q : D ⥤ DG.DGCat) [Q.Monoidal] : (π Q).CoreMonoidal where
  εIso := .refl _
  μIso _ _ := .refl _
  μIso_hom_natural_left f X := Functor.LaxMonoidal.μ_natural_left (𝟭 D) f.base X.base
  μIso_hom_natural_right X f := Functor.LaxMonoidal.μ_natural_right (𝟭 D) X.base f.base
  associativity X Y Z := Functor.LaxMonoidal.associativity (𝟭 D) X.base Y.base Z.base
  left_unitality X := Functor.LaxMonoidal.left_unitality (𝟭 D) X.base
  right_unitality X := Functor.LaxMonoidal.right_unitality (𝟭 D) X.base

instance : (π Q).Monoidal := (coreπ Q).toMonoidal

end TotalRepOver

end

end OAI.CategoryTheory.DG

/-! The symmetric monoidal category of DG categories with representation, pulled back along a
symmetric monoidal functor. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

namespace TotalRepOver

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal DGModule

universe v u
variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
  {Q : D ⥤ DG.DGCat} [Q.Braided]
  {X Y Z W : TotalRepOver Q}

def swap (X Y : TotalRepOver Q) : X ⊗ Y ⟶ Y ⊗ X :=
  viewed (tensorView X Y) (tensorView Y X)
    (β_ X.base Y.base).hom (DGModule.braid _ _) (by
      change Q.map _ ≫ δ Q _ _ = δ Q _ _ ≫ _
      rw [Q.map_braiding, Category.assoc, Category.assoc, μ_δ, Category.comp_id])

lemma sends_swap (x : X.FiberPoint) (y : Y.FiberPoint) :
    Sends (swap X Y) (pair x y) (pair y x) (β_ x.complex y.complex).hom := by
  unfold swap
  apply sends_viewed
  exact (mapsFiber_braid x y).congr (tensor_push x y).symm (tensor_push y x).symm HEq.rfl

open BraidedCategory SymmetricCategory

lemma swap_swap (X Y : TotalRepOver Q) : swap X Y ≫ swap Y X = 𝟙 _ := by
  apply fiberPoint_ext (symmetry X.base Y.base)
  intro p
  obtain ⟨x, y, rfl⟩ := pair_surj p
  exact agree ((sends_swap x y).comp (sends_swap _ _)) (sends_id _) (symmetry x.complex y.complex)

def symmetryIso (X Y : TotalRepOver Q) : X ⊗ Y ≅ Y ⊗ X where
  hom := swap X Y
  inv := rebase (swap Y X) (braiding_swap_eq_inv_braiding X.base Y.base)
  hom_inv_id := by erw [rebase_eq, swap_swap]
  inv_hom_id := by erw [rebase_eq, swap_swap]

instance : SymmetricCategory (TotalRepOver Q) where
  braiding := symmetryIso
  symmetry := swap_swap
  braiding_naturality_left f Z := by
    apply fiberPoint_ext (braiding_naturality_left f.base Z.base)
    intro p
    obtain ⟨x, z, rfl⟩ := pair_surj p
    obtain ⟨_, a, s⟩ := sends_exists f x
    exact agree
      ((s.right z).comp (sends_swap _ _))
      ((sends_swap x z).comp (s.left z))
      (braiding_naturality_left a z.complex)
  braiding_naturality_right X _ _ f := by
    apply fiberPoint_ext (braiding_naturality_right X.base f.base)
    intro p
    obtain ⟨x, y, rfl⟩ := pair_surj p
    obtain ⟨_, a, s⟩ := sends_exists f y
    exact agree
      ((s.left x).comp (sends_swap _ _))
      ((sends_swap x y).comp (s.right x))
      (braiding_naturality_right x.complex a)
  hexagon_forward X Y Z := by
    apply fiberPoint_ext (hexagon_forward X.base Y.base Z.base)
    intro p
    obtain ⟨xy, z, rfl⟩ := pair_surj p
    obtain ⟨x, y, rfl⟩ := pair_surj xy
    exact agree
      ((sends_reassoc x y z).comp ((sends_swap ..).comp (sends_reassoc y z x)))
      (((sends_swap x y).right z).comp ((sends_reassoc ..).comp ((sends_swap x z).left y)))
      (hexagon_forward x.complex y.complex z.complex)
  hexagon_reverse X Y Z := by
    apply fiberPoint_ext (hexagon_reverse X.base Y.base Z.base)
    intro p
    obtain ⟨x, yz, rfl⟩ := pair_surj p
    obtain ⟨y, z, rfl⟩ := pair_surj yz
    exact agree
      ((sends_reassocInv x y z).comp ((sends_swap ..).comp (sends_reassocInv z x y)))
      (((sends_swap y z).left x).comp ((sends_reassocInv ..).comp ((sends_swap x z).right y)))
      (hexagon_reverse x.complex y.complex z.complex)

instance : (π Q).Braided where
  braided X Y :=
    (Category.id_comp (β_ X.base Y.base).hom).trans (Category.comp_id _).symm

end TotalRepOver

end

end OAI.CategoryTheory.DG
