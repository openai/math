import OAI.CategoryTheory.DG.ChainTests
import OAI.CategoryTheory.DG.DGModule.ProjectivelyCofibrant
import OAI.CategoryTheory.DG.OperationSquares

/-!
Linear compatibility equations for module morphisms give a preadditive structure and can be tested
on jointly detecting families.
-/

/-! Linear equations on morphisms of broad modules. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

open BigradedDG MonoidalCategory
open CofiberCalculus StableAbelian

namespace DGModule

variable {A B : DG.DGCat}

instance (M : DGModule A) : PreservesFiniteLimits (externalTensorLeft (B := B) M) :=
  ⟨@fun _ _ _ => ⟨@fun _ => ⟨fun h => ⟨isLimitOfPointwise fun p =>
    isLimitOfPreserves (ev p.2 ⋙ tensorLeft (M.C p.1)) h⟩⟩⟩⟩

instance (M : DGModule B) : PreservesFiniteLimits (externalTensorRight (A := A) M) :=
  ⟨@fun _ _ _ => ⟨@fun _ => ⟨fun h => ⟨isLimitOfPointwise fun p =>
    isLimitOfPreserves (ev p.1 ⋙ tensorRight (M.C p.2)) h⟩⟩⟩⟩

lemma exactCocontinuous_externalTensorLeft (M : DGModule A) :
    ExactCocontinuous (externalTensorLeft (B := B) M) :=
  ⟨fun _ _ _ h => weakEq_externalMap (WeakEq.id _) h,
    preservesSES_of_preserves _, sums_of_preserves _⟩

lemma exactCocontinuous_externalTensorRight (M : DGModule B) :
    ExactCocontinuous (externalTensorRight (A := A) M) :=
  ⟨fun _ _ _ h => weakEq_externalMap h (WeakEq.id _),
    preservesSES_of_preserves _, sums_of_preserves _⟩

instance (M : DGModule A) : (externalTensorLeft (B := B) M).Additive :=
  (exactCocontinuous_externalTensorLeft M).sums.additive

instance (M : DGModule B) : (externalTensorRight (A := A) M).Additive :=
  (exactCocontinuous_externalTensorRight M).sums.additive

end DGModule

open DGModule

namespace TotalRep

variable {A B C : DG.DGCat} {M M' : DGModule A} {N N' : DGModule B}

/-- Vertical lift. -/
noncomputable abbrev vertical (m : M ⟶ M') :
    (show TotalRep from ⟨A, M⟩) ⟶ ⟨A, M'⟩ :=
  ⟨𝟙 A, m⟩

noncomputable def mkHom (f : A ⟶ B) (g : M ⟶ restrict f N) :
    (show TotalRep from ⟨A, M⟩) ⟶ ⟨B, N⟩ :=
  ⟨f, g⟩

lemma mkHom_inj (f : A ⟶ B) (g h : M ⟶ restrict f N) :
    mkHom f g = mkHom f h ↔ g = h :=
  ⟨fun e => eq_of_heq (show HEq (mkHom f g).hom (mkHom f h).hom by rw [e]),
    congrArg (mkHom f)⟩

lemma mkHom_sq (f : A ⟶ B) (g : M ⟶ restrict f N) (g' : M' ⟶ restrict f N')
    (m : M ⟶ M') (n : N ⟶ N') :
    MapSquare (vertical m) (vertical n) (mkHom f g) (mkHom f g') ↔
    m ≫ g' = g ≫ (pull f).map n :=
  ⟨fun h => (mkHom_inj _ _ _).mp h.square.symm,
    fun h => ⟨(congrArg (mkHom f) h).symm⟩⟩

lemma tensor_vertical (m : M ⟶ M') (n : N ⟶ N') :
    (vertical m ⊗ₘ vertical n) = vertical (externalMap m n) :=
  TotalRepOver.hom_ext (id_tensorHom_id A B) fun _ => HEq.rfl

lemma tensorArrow_sq (P : DGModule C) (f : A ⟶ C ⊗ B)
    (g : M ⟶ restrict f (externalTensor P N)) (g' : M' ⟶ restrict f (externalTensor P N'))
    (m : M ⟶ M') (n : N ⟶ N') :
    MapSquare (vertical m) (𝟙 _ ⊗ₘ vertical n) (tensorArrow f g) (tensorArrow f g') ↔
    m ≫ g' = g ≫ (externalTensorLeft P ⋙ pull f).map n := by
  have eq : 𝟙 (show TotalRep from ⟨C, P⟩) = vertical (𝟙 P) := rfl
  rw [eq, tensor_vertical]
  exact mkHom_sq f g g' m (externalMap (𝟙 P) n)

end TotalRep

namespace ModuleRep

open VertexString TotalRep

variable {V : Type} {loose : Bool} {A : AlgebraDiagram V DG.DGCat} {X : ModuleDiagram A loose}
  {K : AlgebraRep A}
variable {x y : VertexString V} {M N : ModuleRep K X}

inductive Step (loose : Bool) (x y : VertexString V)
  | run (f : VertexString.ActiveMap loose x y)
  | cut {l} (p : CutAt x l y)

noncomputable def target (K : AlgebraRep A) (X : ModuleDiagram A loose) (e : Step loose x y) :
    DGModule (X.obj y) ⥤ DGModule (X.obj x) :=
  match e with
  | .run f => pull (X.map f)
  | .cut (l := l) p => externalTensorLeft (K.obj l) ⋙ pull (X.split p)

lemma exactCocontinuous_target (K : AlgebraRep A) (X : ModuleDiagram A loose) (e : Step loose x y) :
    ExactCocontinuous (target K X e) := by
  cases e with
  | run => exact exactCocontinuous_pull _
  | cut => exact (exactCocontinuous_externalTensorLeft _).comp (exactCocontinuous_pull _)

instance (e : Step loose x y) : PreservesFiniteLimits (target K X e) := by
  cases e <;> unfold target <;> dsimp only <;> infer_instance

instance (e : Step loose x y) : (target K X e).Additive :=
  (exactCocontinuous_target _ _ _).sums.additive

/-- All operations, without requiring coherence. -/
structure Layer (K : AlgebraRep A) (X : ModuleDiagram A loose) where
  node (x : VertexString V) : DGModule (X.obj x)
  transition {x y : VertexString V} (e : Step loose x y) : node x ⟶ (target K X e).obj (node y)

noncomputable def transition (M : ModuleRep K X) (e : Step loose x y) :
    M.obj x ⟶ (target K X e).obj (M.obj y) :=
  match e with
  | .run f => M.map f
  | .cut p => M.split p

noncomputable def layer (M : ModuleRep K X) : Layer K X where
  node := M.obj
  transition := M.transition

namespace Layer

variable (R : Layer K X)

noncomputable abbrev totalObj (x : VertexString V) : TotalRep := ⟨_, R.node x⟩

noncomputable def run (f : VertexString.ActiveMap loose x y) : R.totalObj x ⟶ R.totalObj y :=
  mkHom (X.map f) (R.transition (.run f))

noncomputable def cut {l} (p : CutAt x l y) : R.totalObj x ⟶ K.total.obj l ⊗ R.totalObj y :=
  tensorArrow (X.split p) (R.transition (.cut p))

noncomputable abbrev Law := ModuleDiagram.Law K.total R.totalObj R.run R.cut

noncomputable def realize (h : R.Law) : ModuleRep K X where
  obj := R.node
  map f := R.transition (.run f)
  split p := R.transition (.cut p)
  law := h

noncomputable def Respects (S : Layer K X) (m : ∀ x, R.node x ⟶ S.node x) : Prop :=
  ∀ ⦃x y⦄ (e : Step loose x y),
    m x ≫ S.transition e = R.transition e ≫ (target K X e).map (m y)

variable {R} {S : Layer K X} {m : ∀ x, R.node x ⟶ S.node x}

lemma Respects.run (h : R.Respects S m) (f : VertexString.ActiveMap loose x y) :
    MapSquare (vertical (m x)) (vertical (m y)) (R.run f) (S.run f) :=
  (mkHom_sq _ _ _ _ _).mpr (h (.run f))

lemma Respects.cut (h : R.Respects S m) {l} (p : CutAt x l y) :
    MapSquare (vertical (m x)) (𝟙 _ ⊗ₘ vertical (m y)) (R.cut p) (S.cut p) :=
  (tensorArrow_sq _ _ _ _ _ _).mpr (h (.cut p))

noncomputable def hom (hR : R.Law) (hS : S.Law)
    (m : ∀ x, R.node x ⟶ S.node x) (h : R.Respects S m) :
    R.realize hR ⟶ S.realize hS where
  app := m
  maps := {
    nat f := (h.run f).square
    split p := (h.cut p).square.symm
  }

end Layer

lemma layer_law (M : ModuleRep K X) : M.layer.Law := M.law

noncomputable def homMk (m : ∀ x, M.obj x ⟶ N.obj x)
    (h : ∀ ⦃x y⦄ (e : Step loose x y),
      m x ≫ N.transition e = M.transition e ≫ (target K X e).map (m y)) :
    M ⟶ N :=
  Layer.hom M.layer_law N.layer_law m h

lemma hom_ext {f g : M ⟶ N}
    (h : ∀ x, (ModuleRep.ev K X x).map f = (ModuleRep.ev K X x).map g) : f = g :=
  Map.ext (funext h)

@[reassoc] lemma transition_naturality (e : Step loose x y) (f : M ⟶ N) :
    f.component x ≫ N.transition e =
    M.transition e ≫ (target K X e).map (f.component y) := by
  cases e with
  | run g =>
    exact (mkHom_sq _ _ _ _ _).mp (f.total.onMap g)
  | cut p =>
    exact (tensorArrow_sq _ _ _ _ _ _).mp (f.total.onSplit p)

noncomputable def transitionNat (K : AlgebraRep A) (X : ModuleDiagram A loose)
    (e : Step loose x y) :
    ModuleRep.ev K X x ⟶ ModuleRep.ev K X y ⋙ target K X e where
  app M := M.transition e
  naturality _ _ := transition_naturality e

lemma iso_iff (f : M ⟶ N) :
    IsIso f ↔ ∀ x, IsIso (f.component x) := by
  refine ⟨fun _ x => inferInstanceAs (IsIso ((ModuleRep.ev K X x).map f)), fun h => ?_⟩
  have sq ⦃x y⦄ (e : Step loose x y) :
      inv (f.component x) ≫ M.transition e =
      N.transition e ≫ (target K X e).map (inv (f.component y)) := by
    rw [← cancel_epi (f.component x), IsIso.hom_inv_id_assoc,
        transition_naturality_assoc, ← Functor.map_comp, IsIso.hom_inv_id, (target K X e).map_id, comp_id]
  exact ⟨⟨homMk (fun x => inv (f.component x)) sq,
    ModuleRep.hom_ext (fun x => IsIso.hom_inv_id (f.component x)),
    ModuleRep.hom_ext (fun x => IsIso.inv_hom_id (f.component x))⟩⟩

section

local instance : Zero (M ⟶ N) :=
  ⟨homMk (fun _ => 0) fun _ _ _ => by rw [Functor.map_zero, zero_comp, comp_zero]⟩

local instance : Add (M ⟶ N) :=
  ⟨fun f g => homMk (fun x => f.component x + g.component x)
    fun _ _ _ => by
      rw [Functor.map_add, add_comp, comp_add, transition_naturality, transition_naturality]⟩

local instance : Neg (M ⟶ N) :=
  ⟨fun f => homMk (fun x => -f.component x)
    fun _ _ _ => by rw [Functor.map_neg, neg_comp, comp_neg, transition_naturality]⟩

private noncomputable abbrev homAdd (M N : ModuleRep K X) : AddCommGroup (M ⟶ N) where
  zero := 0
  add := (· + ·)
  neg := (-·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := ModuleRep.hom_ext fun x => add_assoc (f.component x) (g.component x) (h.component x)
  zero_add f := ModuleRep.hom_ext fun x => zero_add (f.component x)
  add_zero f := ModuleRep.hom_ext fun x => add_zero (f.component x)
  neg_add_cancel f := ModuleRep.hom_ext fun x => neg_add_cancel (f.component x)
  add_comm f g := ModuleRep.hom_ext fun x => add_comm (f.component x) (g.component x)

end

noncomputable instance : Preadditive (ModuleRep K X) where
  homGroup := ModuleRep.homAdd
  add_comp _ _ _ f g h := ModuleRep.hom_ext fun x =>
    add_comp _ _ _ (f.component x) (g.component x) (h.component x)
  comp_add _ _ _ f g h := ModuleRep.hom_ext fun x =>
    comp_add _ _ _ (f.component x) (g.component x) (h.component x)

instance : (ModuleRep.ev K X x).Additive := ⟨by intros; rfl⟩

end ModuleRep

end

end OAI.CategoryTheory.DG

/-! Detecting coherence on joint families. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

open DGModule TotalRep VertexString MonoidalCategory

variable {J : Type}

namespace TotalRep

def JointlyEpic {Y : TotalRep} {D : J → TotalRep} (a : ∀ j, D j ⟶ Y) : Prop :=
  ∀ ⦃Z : TotalRep⦄ ⦃f g : Y ⟶ Z⦄, f.base = g.base →
    (∀ j, a j ≫ f = a j ≫ g) → f = g

def JointlyMonic {Y : TotalRep} {D : J → TotalRep} (a : ∀ j, Y ⟶ D j) : Prop :=
  ∀ ⦃Z : TotalRep⦄ ⦃f g : Z ⟶ Y⦄, f.base = g.base →
    (∀ j, f ≫ a j = g ≫ a j) → f = g

variable [SmallCategory J] {B : DG.DGCat} {F : J ⥤ DGModule B}

lemma jointlyEpic {c : Cocone F} (h : IsColimit c) :
    JointlyEpic (fun j => vertical (c.ι.app j)) := by
  rintro ⟨_, _⟩ ⟨f, g⟩ ⟨_, g'⟩ rfl w
  exact (mkHom_inj f g g').mpr (h.hom_ext fun j => (mkHom_inj _ _ _).mp (w j))

lemma jointlyMonic {c : Cone F} (h : IsLimit c) :
    JointlyMonic (fun j => vertical (c.π.app j)) := by
  rintro ⟨_, _⟩ ⟨f, g⟩ ⟨_, g'⟩ rfl w
  exact (mkHom_inj f g g').mpr ((isLimitOfPreserves (pull f) h).hom_ext fun j =>
    (mkHom_inj _ _ _).mp (w j))

end TotalRep

structure TotalRep.TensorJointlyMonic {Y : TotalRep} {D : J → TotalRep} (a : ∀ j, Y ⟶ D j) :
    Prop where
  plain : JointlyMonic a
  once (A : TotalRep) : JointlyMonic fun j => 𝟙 A ⊗ₘ a j

lemma TotalRep.TensorJointlyMonic.twice {Y : TotalRep} {D : J → TotalRep}
    {a : ∀ j, Y ⟶ D j} (h : TensorJointlyMonic a) (A B : TotalRep) :
    JointlyMonic fun j => 𝟙 A ⊗ₘ 𝟙 B ⊗ₘ a j := by
  intro Z f g base w
  rw [← cancel_mono (α_ A B Y).inv]
  refine h.once (A ⊗ B) (congrArg (· ≫ _) base) fun j => ?_
  simp only [Category.assoc, id_tensorHom, tensor_whiskerLeft, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc, id_tensorHom] using congrArg (· ≫ (α_ A B _).inv) (w j)

lemma TotalRep.tensorJointlyMonic_of_limit [SmallCategory J] [FinCategory J] {B : DG.DGCat}
    {F : J ⥤ DGModule B}
    {c : Cone F} (h : IsLimit c) :
    TensorJointlyMonic fun j => vertical (c.π.app j) where
  plain := jointlyMonic h
  once A := by
    have eq (j) : 𝟙 A ⊗ₘ vertical (c.π.app j) = vertical (externalMap (𝟙 A.rep) (c.π.app j)) :=
      tensor_vertical (𝟙 A.rep) _
    simp only [eq]
    exact jointlyMonic (isLimitOfPreserves (externalTensorLeft A.rep) h)

namespace ModuleRep.Layer

variable {V : Type} {loose : Bool} {A : AlgebraDiagram V DG.DGCat} {X : ModuleDiagram A loose}
  {K : AlgebraRep A}
variable {x y : VertexString V} {M N : ModuleRep K X}

variable {R : Layer K X} {S : J → Layer K X}

lemma law_in (h : ∀ j, (S j).Law)
    (m : ∀ j x, (S j).node x ⟶ R.node x)
    (t : ∀ j, (S j).Respects R (m j))
    (hi : ∀ x, JointlyEpic (fun j => vertical (m j x))) :
    R.Law where
  map_id x := hi x (X.law.map_id x) fun j =>
    ((t j).run (.id x)).downstairs (.id _) ((h j).map_id x)
  map_comp f g := hi _ (X.law.map_comp f g) fun j =>
    ((t j).run (f.comp g)).downstairs (((t j).run f).comp ((t j).run g))
      ((h j).map_comp f g)
  nat {_ _ _ _ _ _ p q f g a} e := hi _ (X.law.nat e) fun j =>
    (((t j).run f).comp ((t j).cut q)).downstairs
      (((t j).cut p).comp ((K.total.refl.onMap g).tensor ((t j).run a))) ((h j).nat e)
  coassoc p q r s := hi _ (X.law.coassoc p q r s) fun j =>
    (((t j).cut p).comp
      (((K.total.refl.onSplit q).right _).comp (.associator ..))).downstairs
      (((t j).cut r).comp (((t j).cut s).left _)) ((h j).coassoc p q r s)
  start x := hi x (X.law.start x) fun j =>
    (((t j).cut (.start x)).comp ((K.total.refl.onUnit _).right _)).downstairs
      (.unitLeft _) ((h j).start x)

lemma law_out (h : ∀ j, (S j).Law)
    (m : ∀ j x, R.node x ⟶ (S j).node x)
    (t : ∀ j, R.Respects (S j) (m j))
    (ho : ∀ x, TotalRep.TensorJointlyMonic (fun j => vertical (m j x))) :
    R.Law where
  map_id x := (ho x).plain (X.law.map_id x) fun j =>
    ((t j).run (.id x)).upstairs (.id _) ((h j).map_id x)
  map_comp f g := (ho _).plain (X.law.map_comp f g) fun j =>
    ((t j).run (f.comp g)).upstairs (((t j).run f).comp ((t j).run g))
      ((h j).map_comp f g)
  nat {_ _ _ _ _ _ p q f g a} e := (ho _).once _ (X.law.nat e) fun j =>
    (((t j).run f).comp ((t j).cut q)).upstairs
      (((t j).cut p).comp ((K.total.refl.onMap g).tensor ((t j).run a))) ((h j).nat e)
  coassoc p q r s := (ho _).twice _ _ (X.law.coassoc p q r s) fun j =>
    (((t j).cut p).comp
      (((K.total.refl.onSplit q).right _).comp (.associator ..))).upstairs
      (((t j).cut r).comp (((t j).cut s).left _)) ((h j).coassoc p q r s)
  start x := (ho x).once _ (X.law.start x) fun j =>
    (((t j).cut (.start x)).comp ((K.total.refl.onUnit _).right _)).upstairs
      (.unitLeft _) ((h j).start x)

end ModuleRep.Layer

end

end OAI.CategoryTheory.DG
