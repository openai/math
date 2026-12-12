import OAI.CategoryTheory.DG.ExactModuleFunctors

/-!
For a Segal algebra representation and a module diagram without contractions, vertex evaluation
gives an equivalence on Segal representations.
-/

/-! ## The pre-linear category -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

section

open VertexString MonoidalCategory

variable {C : Type u} [Category.{v} C]
variable {V : Type} {P Q : V → C}

/-- Transports for terminal factors of a row. -/
structure EqualityTransport (P : V → C) where
  transport {v w : V} (e : v = w) : P v ⟶ P w
  self (v) : transport (v := v) rfl = 𝟙 _

namespace EqualityTransport

def cast (P : V → C) : EqualityTransport P where
  transport e := eqToHom (congrArg P e)
  self _ := eqToHom_refl _ _

variable (p : EqualityTransport P) (q : EqualityTransport Q)
variable {r s t : V}

@[reassoc] theorem trans (e : r = s) (d : s = t) :
    p.transport e ≫ p.transport d = p.transport (e.trans d) := by
  cases e; cases d; rw [p.self, comp_id]

theorem square (f : ∀ v, P v ⟶ Q v) (e : r = s) :
    p.transport e ≫ f s = f r ≫ q.transport e := by
  cases e; rw [p.self, q.self, id_comp, comp_id]

instance (e : r = s) : IsIso (p.transport e) := by
  cases e; rw [p.self]; infer_instance

variable [MonoidalCategory C]

private theorem tail_coassoc
    {x a b c ab bc m n r : C}
    {u : x ⟶ ab ⊗ c} {v : ab ⟶ a ⊗ b}
    {w : x ⟶ a ⊗ bc} {z : bc ⟶ b ⊗ c}
    (eq : u ≫ v ▷ c ≫ (α_ a b c).hom = w ≫ a ◁ z)
    (f : m ⟶ n) (g : n ⟶ r) :
    ((u ⊗ₘ (f ≫ g)) ≫ (α_ _ _ _).hom) ≫
      v ▷ (c ⊗ r) ≫ (α_ _ _ _).hom =
    ((w ⊗ₘ f) ≫ (α_ _ _ _).hom) ≫
      a ◁ ((z ⊗ₘ g) ≫ (α_ _ _ _).hom) := by
  rw [assoc, ← associator_naturality_left_assoc, ← pentagon,
    ← comp_whiskerRight_assoc]
  rw [← tensorHom_id (_ ≫ _), tensorHom_comp_tensorHom_assoc,
    eq, comp_id, ← id_tensorHom a, ← tensorHom_comp_tensorHom,
    assoc, associator_naturality_assoc, id_tensorHom, assoc,
    whiskerLeft_comp]

def row (p : EqualityTransport P) (A : AlgebraDiagram V C) : ModuleDiagram A false where
  obj x := A.obj x ⊗ P x.finalColor
  map f := A.map f ⊗ₘ p.transport f.finalColor_eq
  split z := (A.split z ⊗ₘ p.transport z.finalColor_eq) ≫ (α_ _ _ _).hom
  law := {
    map_id _ := by rw [A.law.map_id, self, id_tensorHom_id]
    map_comp _ _ := by rw [tensorHom_comp_tensorHom, trans, A.law.map_comp]
    nat e := by
      rw [assoc, ← associator_naturality, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, A.law.nat e, trans, trans]
    coassoc i j k l := by
      rw [← p.trans k.finalColor_eq l.finalColor_eq]
      exact tail_coassoc (A.law.coassoc i j k l) _ _
    start _ := by
      rw [self, tensorHom_id, assoc, ← associator_naturality_left,
        ← comp_whiskerRight_assoc, A.law.start, leftUnitor_tensor_inv]
  }

def rowHom (A : AlgebraDiagram V C) (f : ∀ v, P v ⟶ Q v) :
    (p.row A).Hom (q.row A) where
  app x := 𝟙 _ ⊗ₘ f x.finalColor
  maps := {
    nat g := by
      change (A.map g ⊗ₘ _) ≫ _ = _ ≫ (A.map g ⊗ₘ _)
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, comp_id, id_comp,
        p.square q f]
    split {x l r} i := by
      change (𝟙 _ ⊗ₘ f x.finalColor) ≫ (A.split i ⊗ₘ q.transport i.finalColor_eq) ≫ (α_ _ _ _).hom =
        ((A.split i ⊗ₘ p.transport i.finalColor_eq) ≫ (α_ _ _ _).hom) ≫
          (𝟙 _ ⊗ₘ 𝟙 _ ⊗ₘ f r.finalColor)
      rw [assoc, ← associator_naturality,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
        p.square q f, id_tensorHom_id, id_comp, comp_id]
  }

end EqualityTransport

theorem VertexString.CutAt.finishAt (x : VertexString V) {v : V} (e : x.finalColor = v) :
    CutAt x x (one v) := by cases e; exact finish x

variable [MonoidalCategory C] {A : AlgebraDiagram V C}

namespace ModuleDiagram

variable (X : ModuleDiagram A false) (p : EqualityTransport X.atVertex)
variable {x y : VertexString V}

private theorem fitFinish (f : VertexString.ActiveMap false x y) :
    (CutAt.finishAt x f.finalColor_eq).Fits (.finish y) f f (.id _) where
  left := rfl
  right := hom_ext fun i => by
    change Fin 1 at i
    rw [Subsingleton.elim i 0]
    exact f.final

private theorem transport_finish {v : V} (e : x.finalColor = v) :
    X.split (.finish x) ≫ (𝟙 _ ⊗ₘ p.transport e) = X.split (.finishAt x e) := by
  cases e
  rw [p.self, id_tensorHom_id, comp_id]

def terminate : X.Hom (p.row A) where
  app x := X.split (.finish x)
  maps := {
    nat {x y} f := by
      change X.map f ≫ X.split (.finish y) =
        X.split (.finish x) ≫ (A.map f ⊗ₘ p.transport f.finalColor_eq)
      rw [X.law.nat (fitFinish f), X.law.map_id,
        ← X.transport_finish p, assoc, tensorHom_comp_tensorHom, comp_id, id_comp]
    split {x l r} i := by
      change X.split (.finish x) ≫ (A.split i ⊗ₘ p.transport i.finalColor_eq) ≫ (α_ _ _ _).hom =
        X.split i ≫ (𝟙 _ ⊗ₘ X.split (.finish r))
      rw [id_tensorHom, ← X.law.coassoc (.finishAt x i.finalColor_eq) i,
        ← X.transport_finish p i.finalColor_eq, assoc, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, comp_id, id_comp]
  }

end ModuleDiagram

def AlgebraDiagram.leftUnit (A : AlgebraDiagram V C) (v : V) (Y : C) :
    A.obj (one v) ⊗ Y ⟶ Y :=
  MonoidalCategoryStruct.whiskerRight (A.unit v) Y ≫ (λ_ Y).hom

instance (A : AlgebraDiagram V C) (v : V) (Y : C) : IsIso (A.leftUnit v Y) := by
  unfold AlgebraDiagram.leftUnit; infer_instance

theorem AlgebraDiagram.leftUnit_nat (A : AlgebraDiagram V C) (v : V) {Y Z : C} (f : Y ⟶ Z) :
    (𝟙 _ ⊗ₘ f) ≫ A.leftUnit v Z = A.leftUnit v Y ≫ f := by
  unfold leftUnit
  rw [assoc, ← leftUnitor_naturality,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc]
  rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      id_comp, comp_id, id_comp, comp_id]

theorem ModuleDiagram.finish_leftUnit {loose} (X : ModuleDiagram A loose) (v : V) :
    X.split (.finish (one v)) ≫ A.leftUnit v (X.atVertex v) = 𝟙 _ := by
  erw [AlgebraDiagram.leftUnit, X.law.start_assoc (one v), Iso.inv_hom_id]

end

section

open DGModule hiding assoc
open RepLift TotalRepOver VertexString MonoidalCategory

variable {V : Type}

namespace SlotRepresentation

/-- A family of represented objects in the total category. -/
abbrev totalFamily {Z : V → DG.DGCat} (P : ∀ v, DGModule (Z v)) (v : V) : TotalRep :=
  ⟨_, P v⟩

noncomputable def transport {Z : V → DG.DGCat} (P : ∀ v, DGModule (Z v)) :
    EqualityTransport (totalFamily P) where
  transport e := ⟨(EqualityTransport.cast Z).transport e, by cases e; exact 𝟙 _⟩
  self _ := rfl

variable {A : AlgebraDiagram V DG.DGCat}
variable (K : AlgebraRep A) {Z : V → DG.DGCat}

noncomputable def extendFamily (P : ∀ v, DGModule (Z v)) :
    ModuleRep K ((EqualityTransport.cast Z).row A) :=
  ((transport P).row K.total).moduleRep

lemma extendFamily_segal (hk : K.Segal) (P : ∀ v, DGModule (Z v)) :
    (extendFamily K P).Segal := by
  rw [AlgebraRep.segal_iff] at hk
  rw [ModuleRep.segal_iff]
  intro x l r i
  exact ((hk i).tensor (FiberQuasi.ofIso ((transport P).transport i.finalColor_eq))).comp
    (FiberQuasi.ofIso (α_ _ _ _).hom)

variable {P Q : ∀ v, DGModule (Z v)}

private noncomputable def fromTotal {X : ModuleDiagram A false} {M N : ModuleRep K X}
    (f : M.total.Hom N.total) (g : ∀ x, M.obj x ⟶ N.obj x)
    (e : ∀ x, TotalRep.vertical (g x) = f.app x) : M ⟶ N where
  app := g
  maps := (congrArg (ModuleDiagram.Maps K.total.refl M.total N.total)
    (funext e)).mpr f.maps

noncomputable def extendFamilyMap (g : ∀ v, P v ⟶ Q v) : extendFamily K P ⟶ extendFamily K Q :=
  fromTotal K
    ((transport P).rowHom (transport Q) K.total (fun v => TotalRep.vertical (g v)))
    (fun x => (externalTensorLeft (K.obj x)).map (g x.finalColor))
    (fun x => (TotalRep.tensor_vertical (𝟙 (K.obj x)) (g x.finalColor)).symm)

noncomputable def extendUnit {X : ModuleDiagram A false} (M : ModuleRep K X) :
    ModuleRep.Map K.refl (X.terminate (.cast _)) M (extendFamily K M.atVertex) where
  app x := M.split (.finish x)
  maps := (M.total.terminate (transport M.atVertex)).maps

end SlotRepresentation
end

/-! ## Empty row reduction -/

section

open DGModule hiding assoc
open RepLift TotalRepOver VertexString MonoidalCategory

namespace TotalRep

variable {A B : DG.DGCat} (M : DGModule A) (f : B ⟶ A ⊗ B)

abbrev onRep {A : DG.DGCat} (N : DGModule A) : TotalRep := ⟨_, N⟩

def tensorRestrict : DGModule B ⥤ DGModule B :=
  externalTensorLeft M ⋙ pull f

/-- A coherent family of inverses from the unit. -/
structure UnitAction where
  arrow (N : DGModule B) : onRep M ⊗ onRep N ⟶ onRep N
  iso (N) : IsIso (arrow N)
  base (N) : f ≫ (arrow N).base = 𝟙 _
  nat {N P} (g : N ⟶ P) :
    (𝟙 _ ⊗ₘ vertical g) ≫ arrow P = arrow N ≫ vertical g

attribute [instance] UnitAction.iso

namespace UnitAction

variable {M f}
variable (t : UnitAction M f)

theorem hasLift (N) : HasLift f (fun h => h ≫ t.arrow N = 𝟙 _) := by
  refine ⟨inv (t.arrow N), ?_, IsIso.inv_hom_id _⟩
  have : IsIso (t.arrow N).base :=
    inferInstanceAs (IsIso (forgetRep.map (t.arrow N)))
  rw [← cancel_mono (t.arrow N).base, t.base]
  exact congrArg forgetRep.map (IsIso.inv_hom_id (t.arrow N))

def slot (t : UnitAction M f) (N) : N ⟶ (tensorRestrict M f).obj N :=
  (t.hasLift N).split

theorem sec (N) : tensorArrow f (t.slot N) ≫ t.arrow N = 𝟙 _ :=
  (t.hasLift N).split_spec

theorem slot_iso (N) : IsIso (t.slot N) := by
  have : IsIso (tensorArrow f (t.slot N)) := by
    have e : tensorArrow f (t.slot N) = inv (t.arrow N) := by
      rw [← cancel_mono (t.arrow N), t.sec, IsIso.inv_hom_id]
    rw [e]
    infer_instance
  exact (cartesian_iff (tensorArrow f (t.slot N))).mp (Cartesian.ofIso _)

theorem eq_slot {N} (g : N ⟶ (tensorRestrict M f).obj N)
    (h : tensorArrow f g ≫ t.arrow N = 𝟙 _) :
    g = t.slot N := by
  apply (mkHom_inj f g _).mp
  change tensorArrow f g = tensorArrow f (t.slot N)
  rw [← cancel_mono (t.arrow N), h, t.sec]

def slotIso (t : UnitAction M f) : 𝟭 _ ≅ tensorRestrict M f :=
  NatIso.ofComponents (fun N => @asIso _ _ _ _ (t.slot N) (t.slot_iso N)) fun {N P} g => by
    refine (tensorArrow_sq M f (t.slot N) (t.slot P) g g).mp ⟨?_⟩
    rw [← cancel_mono (t.arrow P), _root_.CategoryTheory.Category.assoc,
        _root_.CategoryTheory.Category.assoc, t.nat,
      t.sec, comp_id, ← _root_.CategoryTheory.Category.assoc, t.sec, id_comp]

end UnitAction
end TotalRep

variable {V : Type} {A : AlgebraDiagram V DG.DGCat} {loose : Bool}

section

variable (K : AlgebraRep A) (X : ModuleDiagram A loose)

/-- Empty row at a vertex. -/
abbrev AlgebraRep.unitAction (v : V) : DGModule (X.atVertex v) ⥤ DGModule (X.atVertex v) :=
  TotalRep.tensorRestrict (K.obj (VertexString.one v)) (X.split (.finish _))

def AlgebraRep.unitActionData (v : V) :
    TotalRep.UnitAction (K.obj (VertexString.one v)) (X.split (.finish (VertexString.one v))) where
  arrow N := K.total.leftUnit v (TotalRep.onRep N)
  iso N := inferInstanceAs (IsIso (K.total.leftUnit v (TotalRep.onRep N)))
  base _ := X.finish_leftUnit v
  nat g := K.total.leftUnit_nat v (TotalRep.vertical g)

def AlgebraRep.emptyIso (v : V) : 𝟭 _ ≅ K.unitAction X v :=
  (K.unitActionData X v).slotIso

end

theorem ModuleRep.split_empty {K : AlgebraRep A} {X : ModuleDiagram A loose} (M : ModuleRep K X)
    (v : V) :
    M.split (.finish (VertexString.one v)) = (K.emptyIso X v).hom.app (M.atVertex v) :=
  (K.unitActionData X v).eq_slot _ (M.total.finish_leftUnit v)

end

/-! ## Splitting into a tight module -/

section

open VertexString SlotRepresentation CofiberCalculus StableAbelian

variable {V : Type} {A : AlgebraDiagram V DG.DGCat}

namespace ModuleRep

variable (K : AlgebraRep A) (X : ModuleDiagram A false)

abbrev extendFromFinal (x : VertexString V) :
    DGModule (X.atVertex x.finalColor) ⥤ DGModule (X.obj x) :=
  target K X (.cut (.finish x))

lemma exactCocontinuous_extendFromFinal (x : VertexString V) :
    ExactCocontinuous (extendFromFinal K X x) :=
  exactCocontinuous_target _ _ _

abbrev Family := ∀ v, DGModule (X.atVertex v)

private noncomputable def pullFromTerminal :=
  pull K.cartesian_refl (X.terminate (.cast _))

/-- Tight module from a bare family. -/
noncomputable def ofFamily (P : Family X) : ModuleRep K X :=
  { (pullFromTerminal K X).obj (extendFamily K P) with
    obj x := (extendFromFinal K X x).obj (P x.finalColor) }

variable {P Q R : Family X}

noncomputable def mapFamily (g : ∀ v, P v ⟶ Q v) :
    ofFamily K X P ⟶ ofFamily K X Q :=
  { (pullFromTerminal K X).map (extendFamilyMap K g) with
    app x := (extendFromFinal K X x).map (g x.finalColor) }

variable {K X} {M N : ModuleRep K X}

noncomputable def toFamily (M : ModuleRep K X) : M ⟶ ofFamily K X M.atVertex :=
  { (extendUnit K M).verticalMap K.cartesian_refl with
    app x := M.split (.finish x) }

theorem segal_ofFamily (h : K.Segal) (P : Family X) : (ofFamily K X P).Segal :=
  (extendFamily_segal K h P).res K.cartesian_refl _

theorem Segal.weakEq_toFamily (h : M.Segal) : WeakEq M.toFamily := fun _ => h _

theorem toFamily_natural (f : M ⟶ N) :
    M.toFamily ≫ mapFamily K X (fun v => f.component (one v)) = f ≫ N.toFamily :=
  ModuleRep.hom_ext fun x => (transition_naturality (.cut (.finish x)) f).symm

theorem mapFamily_weakEq (g : ∀ v, P v ⟶ Q v) (h : ∀ v, WeakEq (g v)) :
    WeakEq (mapFamily K X g) :=
  fun x => (exactCocontinuous_extendFromFinal K X x).homotopical (h _)

theorem mapFamily_comp (f : ∀ v, P v ⟶ Q v) (g : ∀ v, Q v ⟶ R v) :
    mapFamily K X (fun v => f v ≫ g v) =
      mapFamily K X f ≫ mapFamily K X g :=
  ModuleRep.hom_ext fun x => (extendFromFinal K X x).map_comp _ _

/-- Reading the bare module after splitting. -/
noncomputable def atVertexIso (K : AlgebraRep A) (X : ModuleDiagram A false) (P : Family X)
    (v : V) :
    P v ≅ (ofFamily K X P).atVertex v :=
  (K.emptyIso X v).app _

theorem toFamily_atVertexIso (M : ModuleRep K X) (v : V) :
    M.toFamily.component (one v) = (atVertexIso K X M.atVertex v).hom :=
  M.split_empty v

theorem atVertexIso_natural (g : ∀ v, P v ⟶ Q v) (v : V) :
    g v ≫ (atVertexIso K X Q v).hom =
    (atVertexIso K X P v).hom ≫ (mapFamily K X g).component (one v) :=
  (K.emptyIso X v).hom.naturality _

end ModuleRep
end

/-! ## Pre-linear modules and bare modules -/

open VertexString StableAbelian CofiberCalculus

variable {V : Type} {A : AlgebraDiagram V DG.DGCat} {K : AlgebraRep A}

namespace ModuleRep

section

variable {loose : Bool} {X : ModuleDiagram A loose} {M N : ModuleRep K X}

theorem derivedEval_sub (x : VertexString V) (f g : DerivedHom M N) :
    derivedEval K X x (f - g) = derivedEval K X x f - derivedEval K X x g :=
  have := (exactCocontinuous_ev K X x).exactSums.sums.additive
  (exactCocontinuous_ev K X x).homotopical.lift.map_sub

lemma ac_of_obj (h : ∀ x, Acyclic (M.obj x)) : Acyclic M :=
  fun x => (h x).weakEq ((exactCocontinuous_ev K X x).preservesSES.acyclic
    (exactCocontinuous_ev K X x).homotopical acyclic_zero) _

end

variable {X : ModuleDiagram A false} {M N : ModuleRep K X}

lemma acyclic_ofFamily (P : Family X) (h : ∀ v, Acyclic (P v)) :
    Acyclic (ofFamily K X P) :=
  ac_of_obj fun x =>
    (exactCocontinuous_extendFromFinal K X x).preservesSES.acyclic
      (exactCocontinuous_extendFromFinal K X x).homotopical (h _)

lemma Segal.vertexEvaluation_null (h : N.Segal) (f : M ⟶ N)
    (hf : ∀ v, Null (f.component (one v))) :
    Null f := by
  refine Null.of_post ?_ h.weakEq_toFamily
  rw [← toFamily_natural]
  apply Null.pre
  choose P a b hP e using hf
  exact ⟨ofFamily K X P, mapFamily K X a, mapFamily K X b, acyclic_ofFamily P hP,
    (mapFamily_comp _ _).symm.trans (congrArg _ (funext e))⟩

lemma Segal.vertexEvaluation_zero (h : N.Segal) (f : DerivedHom M N)
    (hf : ∀ v, derivedEval K X (one v) f = 0) :
    f = 0 := by
  obtain ⟨_, s, g, w, e⟩ := post f
  have sg := ((closed_segal K X).weakEq s w).mp h
  have := w.isIso
  rw [← cancel_mono (ho s), e, zero_comp, ← null_iff]
  refine Segal.vertexEvaluation_null sg g (fun v => ?_)
  rw [null_iff, ← derivedEval_ho, ← e, HoAction.comp, hf, zero_comp]

lemma derivedEval_ofFamily (P : Family X) (g : ∀ v, M.atVertex v ⟶ P v) (v : V) :
    derivedEval K X (one v) (ho (M.toFamily ≫ mapFamily K X g)) =
    ho (g v) ≫ ho (atVertexIso K X P v).hom := by
  rw [← ho_comp, atVertexIso_natural, ← toFamily_atVertexIso M, derivedEval_ho]
  rfl

theorem Segal.vertexEvaluation_bijective (h : N.Segal) (M : ModuleRep K X) :
    Function.Bijective
      (fun f : DerivedHom M N => fun v => derivedEval K X (one v) f) := by
  constructor
  · intro f g e
    rw [← sub_eq_zero]
    exact h.vertexEvaluation_zero _ fun v => by rw [derivedEval_sub, sub_eq_zero]; exact congrFun e v
  · intro g
    choose P s k w e using fun v => post (g v)
    have hw : WeakEq (N.toFamily ≫ mapFamily K X s) :=
      h.weakEq_toFamily.comp (mapFamily_weakEq _ w)
    have := hw.isIso
    let f := ho (M.toFamily ≫ mapFamily K X k) ≫ inv (ho (N.toFamily ≫ mapFamily K X s))
    refine ⟨f, funext fun v => ?_⟩
    rw [← cancel_mono (derivedEval K X (one v) (ho (N.toFamily ≫ mapFamily K X s)))]
    dsimp only [f]
    rw [← HoAction.comp, assoc, IsIso.inv_hom_id, comp_id,
      derivedEval_ofFamily, derivedEval_ofFamily, ← assoc, e]

end ModuleRep

namespace SegalRep

variable {X : ModuleDiagram A false}

/-- Bare family. -/
def vertices (K : AlgebraRep A) (X : ModuleDiagram A false) :
    SegalRep K X ⥤ ∀ v, Ho (DGModule (X.atVertex v)) where
  obj M v := (atVertex K X v).obj M
  map f v := (atVertex K X v).map f
  map_id _ := funext fun v => (atVertex K X v).map_id _
  map_comp _ _ := funext fun v => (atVertex K X v).map_comp _ _

instance : (vertices K X).Faithful := by
  constructor
  intro M N f g e
  have h : f.hom = g.hom := (N.segal.vertexEvaluation_bijective M.raw).1 e
  exact ObjectProperty.hom_ext _ h

instance : (vertices K X).Full :=
  ⟨fun {M N} f =>
    let ⟨g, e⟩ := (N.segal.vertexEvaluation_bijective M.raw).2 f
    ⟨⟨g⟩, e⟩⟩

end SegalRep

section

variable {C : Type u} [Category.{v} C] [Abelian C] [Relative C]
  [HasCoproducts.{0} C] [StableAbelian C]

theorem StableAbelian.Acyclic.univalent {x y : C} (h : Acyclic x) (f g : DerivedHom x y) :
    f = g := by
  have := (h.weakEq h (0 : x ⟶ x)).isIso
  rw [← cancel_epi (ho (0 : x ⟶ x)), ho_zero, zero_comp, zero_comp]

end

namespace ModuleRep

variable {X : ModuleDiagram A false} {v : V}
variable {M N : ModuleRep K X}

/-- Bare modules are acyclic off v. -/
def SupportedAt (M : ModuleRep K X) (v : V) : Prop :=
  ∀ w, w ≠ v → Acyclic (M.atVertex w)

theorem Segal.vertexEvaluation_bijective_of_supportedAt (h : N.Segal) (m : M.SupportedAt v) :
    Function.Bijective (fun g : DerivedHom M N => derivedEval K X (one v) g) := by
  classical
  constructor
  · intro f g e
    refine (h.vertexEvaluation_bijective M).1 (funext fun w => ?_)
    by_cases p : w = v
    · subst p; exact e
    · exact (m w p).univalent _ _
  · intro f
    let g : ∀ w, DerivedHom (M.atVertex w) (N.atVertex w) :=
      Function.update (fun w => (0 : DerivedHom (M.atVertex w) (N.atVertex w))) v f
    obtain ⟨g', e⟩ := (h.vertexEvaluation_bijective M).2 g
    exact ⟨g', (congrFun e v).trans (Function.update_self ..)⟩

theorem SupportedAt.of_weakEq (h : N.SupportedAt v) (f : M ⟶ N) (w : WeakEq f) : M.SupportedAt v :=
  fun q p => (acyclic_iff (w (one q))).mpr (h q p)

theorem exists_supportedAt (hk : K.Segal) (v : V) (B : DGModule (X.atVertex v)) :
    ∃ M : ModuleRep K X,
      M.Segal ∧ M.SupportedAt v ∧ Nonempty (B ≅ M.atVertex v) := by
  classical
  let P : Family X := Function.update (fun w => (0 : DGModule (X.atVertex w))) v B
  refine ⟨ofFamily K X P, segal_ofFamily hk _, ?_, ⟨?_⟩⟩
  · intro w p
    have : Acyclic (P w) := by
      simpa only [P, Function.update_of_ne p] using acyclic_zero
    exact (acyclic_iff (WeakEq.iso (atVertexIso K X P w).hom)).mp this
  · have e : P v = B := Function.update_self ..
    exact eqToIso e.symm ≪≫ atVertexIso K X P v

end ModuleRep

end

end OAI.CategoryTheory.DG
