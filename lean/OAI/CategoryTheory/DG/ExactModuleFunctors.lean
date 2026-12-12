import OAI.CategoryTheory.DG.AbelianModules
import OAI.CategoryTheory.DG.DerivedModuleMaps

/-!
Restriction, change of coefficients and cocone lifts give exact functors preserving coproducts under
pointwise hypotheses.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

namespace CofiberCalculus

universe v'' u''

variable {C : Type u} [Category.{v} C] [Preadditive C] [CofiberCalculus C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D] [CofiberCalculus D]
variable {E : Type u''} [Category.{v''} E] [Preadditive E] [CofiberCalculus E]

structure ExactSums (F : C ⥤ D) : Prop where
  exact : Exact F
  sums : Sums F

namespace ExactSums

variable {F : C ⥤ D}

lemma comp {G : D ⥤ E} (f : ExactSums F) (g : ExactSums G) :
    ExactSums (F ⋙ G) := ⟨f.exact.comp g.exact, f.sums.comp g.sums⟩

lemma iso {G : C ⥤ D} (f : ExactSums F) (e : F ≅ G) :
    ExactSums G := ⟨f.exact.iso e, f.sums.iso e⟩

lemma cancel {G : D ⥤ E} [G.Full] [G.Faithful] [UniqueCofibers E]
    (g : ExactSums G) (h : ExactSums (F ⋙ G)) : ExactSums F :=
  ⟨fun _ _ _ _ _ t => g.exact.reflect (h.exact t),
    fun _ _ _ _ s => IsSum.reflect G (h.sums s)⟩

end ExactSums

end CofiberCalculus

open CofiberCalculus StableAbelian

lemma StableAbelian.ExactCocontinuous.exactSums
    {C : Type u} [Category.{v} C] [Abelian C] [Relative C]
    [HasCoproducts.{0} C] [StableAbelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [Relative D]
    [HasCoproducts.{0} D] [StableAbelian D] {F : C ⥤ D} (h : ExactCocontinuous F) :
    ExactSums h.homotopical.lift :=
  ⟨h.exact, h.lift_sums⟩

variable {V W : Type} {loose : Bool}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {K : AlgebraRep A} {L : AlgebraRep B}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose}
  {j : V → W} {a : AlgebraDiagram.Map j A B} {c : AlgebraRep.Map a K L}

lemma ModuleRep.exactCocontinuous_pull (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) :
    ExactCocontinuous (pull hc u) :=
  exactCocontinuous_of_ev fun x => (exactCocontinuous_ev L Y _).comp
    (DGModule.exactCocontinuous_pull (u.app x))

lemma ModuleRep.exactCocontinuous_pushCoeff (X : ModuleDiagram A loose) {K' : AlgebraRep A}
    (w : K ⟶ K') :
    ExactCocontinuous (pushCoeff X w) :=
  exactCocontinuous_of_ev fun _ => exactCocontinuous_ev _ _ _

namespace SegalRep

section

variable (K X)

lemma exactSums_inclusion : ExactSums (inclusion K X) :=
  ⟨exact_inclusion K X, sums_inclusion K X⟩

end

lemma exactSums_lift {loose' : Bool} {Y : ModuleDiagram B loose'}
    {F : ModuleRep K X ⥤ ModuleRep L Y} (n : ExactCocontinuous F)
    (s : ∀ ⦃M : ModuleRep K X⦄, M.Segal → (F.obj M).Segal) :
    ExactSums (lift F n.homotopical s) :=
  (exactSums_inclusion L Y).cancel ((exactSums_inclusion K X).comp n.exactSums)

lemma exactSums_pull (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) : ExactSums (pull hc u) :=
  exactSums_lift (ModuleRep.exactCocontinuous_pull hc u) _

lemma exactSums_pushCoeff (X : ModuleDiagram A loose) {K' : AlgebraRep A} {w : K ⟶ K'}
    (hw : WeakEq w) :
    ExactSums (pushCoeff X hw) :=
  exactSums_lift (ModuleRep.exactCocontinuous_pushCoeff X w) _

end SegalRep

end

end OAI.CategoryTheory.DG

/-!
## Formula for a free generator

To show a linear module free on a bare module at v, check the `FreeAtEdges` formula at each
colour q.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

open DGModule hiding assoc
open VertexString MonoidalCategory

variable {V : Type} {A : AlgebraDiagram V DG.DGCat} {K : AlgebraRep A} {loose : Bool}

/-- External product then restrict. -/
def DGModule.derivedTensorPull {B C D : DG.DGCat} (f : D ⟶ B ⊗ C) (M : DGModule B) :
    HoAction (fun N : DGModule C => restrict f (externalTensor M N)) :=
  (exactCocontinuous_externalTensorLeft M).homotopical.hoAction.trans (derivedRestrict f)

theorem DGModule.derivedTensorPull_ho {B C D : DG.DGCat} (f : D ⟶ B ⊗ C) (M : DGModule B)
    {P Q : DGModule C} (g : P ⟶ Q) :
    derivedTensorPull f M (ho g) = ho ((externalTensorLeft M ⋙ pull f).map g) := by
  unfold derivedTensorPull
  rw [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho, derivedRestrict_ho]
  rfl

section

variable {X : ModuleDiagram A loose} {x y l r : VertexString V}

def AlgebraRep.tensorRestrict (K : AlgebraRep A) (X : ModuleDiagram A loose) (p : CutAt x l r) :=
  DGModule.derivedTensorPull (X.split p) (K.obj l)

namespace ModuleRep

variable {M N : ModuleRep K X}

@[reassoc] theorem derivedEval_map (f : VertexString.ActiveMap loose x y) (g : DerivedHom M N) :
    derivedEval K X x g ≫ ho (N.map f) =
      ho (M.map f) ≫ derivedRestrict (X.map f) (derivedEval K X y g) := by
  apply (derivedEval K X x).natural ((derivedEval K X y).trans (derivedRestrict (X.map f)))
    (fun Z => ho (Z.map f)) _ g
  intro _ _ h
  rw [HoAction.trans_apply, derivedEval_ho, derivedEval_ho, derivedRestrict_ho, ← ho_comp,
      ← ho_comp]
  exact congrArg ho (transition_naturality (.run f) h)

@[reassoc] theorem derivedEval_split (p : CutAt x l r) (g : DerivedHom M N) :
    derivedEval K X x g ≫ ho (N.split p) =
      ho (M.split p) ≫ K.tensorRestrict X p (derivedEval K X r g) := by
  apply (derivedEval K X x).natural ((derivedEval K X r).trans (K.tensorRestrict X p))
    (fun Z => ho (Z.split p)) _ g
  intro _ _ h
  unfold AlgebraRep.tensorRestrict
  rw [HoAction.trans_apply, derivedEval_ho, derivedEval_ho, DGModule.derivedTensorPull_ho,
      ← ho_comp, ← ho_comp]
  exact congrArg ho (transition_naturality (.cut p) h)

end ModuleRep

def SegalRep.splitIso (M : SegalRep K X) (p : CutAt x l r) :
    Ho.of (M.raw.obj x) ≅
    Ho.of (restrict (X.split p) (externalTensor (K.obj l) (M.raw.obj r))) :=
  (M.segal p).isoHo

end

variable {X : ModuleDiagram A} {v : V}

namespace ModuleDiagram

/-- Edge action into the bare module slot. -/
abbrev actEdge (X : ModuleDiagram A) (q v : V) :
    X.obj tune⟦q, v⟧ ⟶ X.atVertex q :=
  X.map (.consume (one q) v)

end ModuleDiagram

abbrev AlgebraRep.edgeRep (K : AlgebraRep A) (X : ModuleDiagram A) (q : V)
    (B : DGModule (X.atVertex v)) : DGModule (X.obj tune⟦q, v⟧) :=
  restrict (X.split (.finish _)) (externalTensor (K.obj _) B)

namespace SegalRep

variable {B B' : DGModule (X.atVertex v)}

def edgeActionMap (M : SegalRep K X) (u : DerivedHom B (M.raw.atVertex v)) (q : V) :
    DerivedHom (K.edgeRep X q B) (restrict (X.actEdge q v) (M.raw.atVertex q)) :=
  K.tensorRestrict X (.finish tune⟦q, v⟧) u ≫ (M.splitIso _).inv ≫
    ho (M.raw.map (.consume (one q) v))

/-- Pointwise induction formula, tested at all colours. -/
def FreeAtEdges (M : SegalRep K X) (u : DerivedHom B (M.raw.atVertex v)) : Prop :=
  ∀ q, UniversalArrow (derivedRestrict (X.actEdge q v)) (M.edgeActionMap u q)

variable {M N : SegalRep K X}

@[reassoc]
theorem splitIso_natural {x l r : VertexString V} (p : CutAt x l r) (f : M ⟶ N) :
    K.tensorRestrict X p ((SegalRep.ev K X r).map f) ≫ (N.splitIso p).inv =
    (M.splitIso p).inv ≫ (SegalRep.ev K X x).map f := by
  rw [← cancel_epi (M.splitIso p).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (N.splitIso p).hom, _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc, Iso.inv_hom_id, comp_id]
  exact (ModuleRep.derivedEval_split p f.hom).symm

theorem edgeActionMap_post (u : DerivedHom B (M.raw.atVertex v)) (q : V) (f : M ⟶ N) :
    N.edgeActionMap (u ≫ (atVertex K X v).map f) q =
    M.edgeActionMap u q ≫ derivedRestrict (X.actEdge q v) ((atVertex K X q).map f) := by
  unfold edgeActionMap
  rw [HoAction.comp, _root_.CategoryTheory.Category.assoc]
  erw [splitIso_natural_assoc (.finish tune⟦q, v⟧) f, _root_.CategoryTheory.Category.assoc,
      _root_.CategoryTheory.Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    (ModuleRep.derivedEval_map (.consume (one q) v) f.hom))

theorem edgeActionMap_pre (u : DerivedHom B (M.raw.atVertex v)) (q : V) (i : DerivedHom B' B) :
    M.edgeActionMap (i ≫ u) q =
    K.tensorRestrict X (.finish tune⟦q, v⟧) i ≫ M.edgeActionMap u q := by
  unfold edgeActionMap
  rw [HoAction.comp, _root_.CategoryTheory.Category.assoc]

theorem FreeAtEdges.post_iff {u : DerivedHom B (M.raw.atVertex v)} (h : M.FreeAtEdges u)
    (f : M ⟶ N) :
    N.FreeAtEdges (u ≫ (atVertex K X v).map f) ↔ IsIso f := by
  have e : N.FreeAtEdges (u ≫ (atVertex K X v).map f) ↔
      ∀ q, IsIso ((atVertex K X q).map f) :=
    forall_congr' fun q => by rw [edgeActionMap_post]; exact (h q).post_iff _
  rw [e]
  exact ⟨isIso_of_atVertex _, fun _ _ => by infer_instance⟩

theorem FreeAtEdges.pre {u : DerivedHom B (M.raw.atVertex v)} (h : M.FreeAtEdges u)
    (i : DerivedHom B' B) [IsIso i] : M.FreeAtEdges (i ≫ u) := by
  intro q
  rw [edgeActionMap_pre]
  exact (h q).pre _

end SegalRep

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

open StableAbelian CofiberCalculus

namespace ModuleCocone

variable {V : Type} {B : AlgebraDiagram V DG.DGCat} {K : AlgebraRep B}
  {F : ModuleDiagram B} {Z : DG.DGCat}
  {C : ModuleCocone K F Z}

theorem exactCocontinuous_atVertex (C : ModuleCocone K F Z) (p : V) :
    ExactCocontinuous (C.raw ⋙ ModuleRep.ev K F (one p)) :=
  (DGModule.exactCocontinuous_pull (C.leg p)).iso (C.evalIso p).symm

theorem liftsToSegalRep (C : ModuleCocone K F Z) (s : ∀ E, (C.raw.obj E).Segal) :
    C.LiftsToSegalRep :=
  ⟨s, SegalRep.homotopical_of_atVertex s (fun p => (C.exactCocontinuous_atVertex p).homotopical)⟩

theorem LiftsToSegalRep.exactSums (h : C.LiftsToSegalRep) : ExactSums h.lift :=
  ⟨SegalRep.exact_enter h.homotopical h.segal
      (fun p => (C.exactCocontinuous_atVertex p).preservesSES),
   SegalRep.sums_enter h.homotopical h.segal (fun p => (C.exactCocontinuous_atVertex p).sums)⟩

end ModuleCocone

end

end OAI.CategoryTheory.DG
