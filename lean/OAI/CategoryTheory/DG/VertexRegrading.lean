import OAI.CategoryTheory.DG.DiagonalDiagram
import OAI.CategoryTheory.DG.QuantumShift
import OAI.CategoryTheory.DG.RestrictionOfScalars

/-!
A weight at each vertex shifts the quantum grading by endpoint differences. Opposite shifts give
inverse equivalences of Segal representations.
-/

/-! ## Twisting -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

variable {V W U : Type} {loose : Bool}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {Z : ModuleDiagram D loose}
  {c : AlgebraRep.Map a K L} {d : AlgebraRep.Map b L T}
  {u : ModuleDiagram.Map a X Y} {w : ModuleDiagram.Map b Y Z}
  {M : ModuleRep K X} {N : ModuleRep L Y} {P : ModuleRep T Z}
  {e : V → ℤ} {s : W → ℤ}

namespace VertexString
variable (e)

abbrev endpointShift (x : VertexString V) : ℤ := e x.initial - e x.finalColor

lemma ActiveMap.endpointShift {x y : VertexString V} (i : ActiveMap false x y) :
    x.endpointShift e = y.endpointShift e := by
  rw [VertexString.endpointShift, i.initial_eq, i.finalColor_eq]

lemma CutAt.endpointShift {x l r : VertexString V} (p : CutAt x l r) :
    x.endpointShift e = l.endpointShift e + r.endpointShift e := by
  unfold VertexString.endpointShift
  rw [p.initial_eq, p.finalColor_eq, p.meet, sub_add_sub_cancel]

lemma endpointShift_one (v) : (one v).endpointShift e = 0 :=
  sub_self _

lemma CutAt.take_endpointShift {x l r : VertexString V} (p : CutAt x l r) :
    e x.initial = l.endpointShift e + e r.initial := by
  rw [p.initial_eq, VertexString.endpointShift, p.meet, sub_add_cancel]

variable {e}

lemma endpointShift_relabel (g : ∀ v, e v = s (j v)) (x : VertexString V) :
    x.endpointShift e = (x.relabel j).endpointShift s := by
  rw [endpointShift, g, g]; rfl

end VertexString

namespace QDegree

def endpointShift (e : V → ℤ) : AlgebraDiagram V QDegree where
  obj x := ofInt (x.endpointShift e)
  map i := hom (i.endpointShift e)
  split p := hom (p.endpointShift e)
  unit v := hom (endpointShift_one e v)
  law := by
    constructor
    case normal => intro; infer_instance
    all_goals intros; apply Subsingleton.elim

def endpointShiftMap (g : ∀ v, e v = s (j v)) :
    AlgebraDiagram.Map j (QDegree.endpointShift e) (QDegree.endpointShift s) where
  app x := hom (endpointShift_relabel g x)
  maps := by constructor <;> intros <;> apply Subsingleton.elim

def vertexShift (e : V → ℤ) (loose : Bool) :
    ModuleDiagram (QDegree.endpointShift e) loose where
  obj x := ofInt (e x.initial)
  map i := hom (congrArg e i.initial_eq)
  split p := hom (p.take_endpointShift e)
  law := by constructor <;> intros <;> apply Subsingleton.elim

def vertexShiftMap (g : ∀ v, e v = s (j v)) (loose : Bool) :
    ModuleDiagram.Map (endpointShiftMap g) (vertexShift e loose) (vertexShift s loose) where
  app x := hom (g x.initial)
  maps := by constructor <;> intros <;> apply Subsingleton.elim

end QDegree

namespace DGModule

variable {P Q R : DG.DGCat} {M : DGModule P} {L : DGModule Q} {N : DGModule R}
  {i j k : ℤ}

def shiftQOver (h : i = j) {p : P ⟶ Q} (f : M ⟶ restrict p L) :
    M.shiftQ i ⟶ restrict p (L.shiftQ j) :=
  shiftQMap h f

lemma weakEq_shiftQOver (h : i = j) {p : P ⟶ Q} (f : M ⟶ restrict p L) :
    WeakEq (shiftQOver h f) ↔ WeakEq f :=
  weakEq_shiftQMap_iff h f

def shiftQSplit (h : k = i + j) {p : P ⟶ Q ⊗ R} (f : M ⟶ restrict p (L.externalTensor N)) :
    M.shiftQ k ⟶ restrict p ((L.shiftQ i).externalTensor (N.shiftQ j)) :=
  shiftQOver h f ≫ (pull p).map (shiftQExternalTensor (rfl (a := i+j)) L N).inv

lemma weakEq_shiftQSplit (h : k = i + j) {p : P ⟶ Q ⊗ R} (f : M ⟶ restrict p (L.externalTensor N)) :
    WeakEq (shiftQSplit h f) ↔ WeakEq f :=
  (WeakEq.left (WeakEq.iso ((pull p).map (shiftQExternalTensor (rfl (a := i+j)) L N).inv))).trans
    (weakEq_shiftQOver h f)

def shiftQUnit (h : k = 0) {p : P ⟶ 𝟙_ DG.DGCat} (f : M ⟶ restrict p scalar) :
    M.shiftQ k ⟶ restrict p scalar :=
  shiftQOver h f ≫ (pull p).map (shiftQZero scalar).inv

end DGModule

open QDegree

namespace TotalRep

variable {i j k : ℤ} {X Y Z : TotalRep}

def shiftQSplit (h : k = i + j) (f : X ⟶ Y ⊗ Z) :
    shiftQ k X ⟶ shiftQ i Y ⊗ shiftQ j Z :=
  tensorArrow _ (DGModule.shiftQSplit h (tensorHom f))

lemma shiftQ_split (h : k = i + j) (f : X ⟶ Y ⊗ Z) :
    shiftQSplit h f = TotalRep.shiftQMap h f ≫ (TotalRep.shiftQTensor rfl Y Z).inv := rfl

def shiftQUnit (h : k = 0) (f : X ⟶ 𝟙_ TotalRep) :
    shiftQ k X ⟶ 𝟙_ TotalRep :=
  unitArrow _ (DGModule.shiftQUnit h f.hom)

lemma shiftQ_unit (h : k = 0) (f : X ⟶ 𝟙_ TotalRep) :
    TotalRep.shiftQUnit h f = TotalRep.shiftQMap h f ≫ (TotalRep.shiftQZero _).inv := rfl

def shiftQFormula : OplaxStructureMaps shiftQFun where
  splitMap f := shiftQSplit (integer_eq f.1) f.2
  unitMap f := TotalRep.shiftQUnit (integer_eq f.1) f.2
  splitMap_eq := by funext _ _ _ f; exact shiftQ_split (integer_eq f.1) f.2
  unitMap_eq := by funext _ f; exact shiftQ_unit (integer_eq f.1) f.2

end TotalRep

namespace AlgebraRep

def twist (e : V → ℤ) (K : AlgebraRep A) : AlgebraRep A where
  obj x := (K.obj x).shiftQ (x.endpointShift e)
  map i := DGModule.shiftQOver (i.endpointShift e) (K.map i)
  split p := DGModule.shiftQSplit (p.endpointShift e) (K.split p)
  unit v := DGModule.shiftQUnit (endpointShift_one e v) (K.unit v)
  law := (TotalRep.shiftQFormula.algebraDiagram ((QDegree.endpointShift e).pair K.total)).law

def Map.twist (g : ∀ v, e v = s (j v)) (c : Map a K L) :
    Map a (K.twist e) (L.twist s) where
  app x := DGModule.shiftQOver (endpointShift_relabel g x) (c.app x)
  maps := by exact ((TotalRep.shiftQFormula.algebraDiagramMap ((endpointShiftMap g).pair c.total)).maps : _)

lemma Segal.twist (e : V → ℤ) (h : K.Segal) : (K.twist e).Segal :=
  fun _ _ _ p => (DGModule.weakEq_shiftQSplit (p.endpointShift e) _).mpr (h p)

lemma Map.Quasi.twist (g : ∀ v, e v = s (j v)) (h : c.Quasi) :
    (c.twist g).Quasi :=
  fun x => (DGModule.weakEq_shiftQOver (endpointShift_relabel g x) _).mpr (h x)

def twisting (A : AlgebraDiagram V DG.DGCat) (e : V → ℤ) : AlgebraRep A ⥤ AlgebraRep A where
  obj := twist e
  map := Map.twist (fun _ => rfl)
  map_id _ := rfl
  map_comp _ _ := by rfl

end AlgebraRep

namespace ModuleRep

def twist (e : V → ℤ) (M : ModuleRep K X) : ModuleRep (K.twist e) X where
  obj x := (M.obj x).shiftQ (e x.initial)
  map i := DGModule.shiftQOver (congrArg e i.initial_eq) (M.map i)
  split p := DGModule.shiftQSplit (p.take_endpointShift e) (M.split p)
  law := (TotalRep.shiftQFormula.moduleDiagram ((vertexShift e loose).pair M.total)).law

def Map.twist (g : ∀ v, e v = s (j v)) (f : Map c u M N) :
    Map (c.twist g) u (M.twist e) (N.twist s) where
  app x := DGModule.shiftQOver (g x.initial) (f.app x)
  maps := by exact ((TotalRep.shiftQFormula.moduleDiagramMap ((vertexShiftMap g loose).pair f.total)).maps : _)

lemma Segal.twist (e : V → ℤ) (h : M.Segal) : (M.twist e).Segal :=
  fun _ _ _ p => (DGModule.weakEq_shiftQSplit (p.take_endpointShift e) _).mpr (h p)

lemma Map.Quasi.twist (g : ∀ v, e v = s (j v))
    {f : Map c u M N} (h : f.Quasi) : (f.twist g).Quasi :=
  fun x => (DGModule.weakEq_shiftQOver (g x.initial) _).mpr (h x)

variable (K X)

def twisting (e : V → ℤ) : ModuleRep K X ⥤ ModuleRep (K.twist e) X where
  obj := twist e
  map := Map.twist (fun _ => rfl)
  map_id _ := rfl
  map_comp _ _ := by rfl

lemma twisting_homotopical (e : V → ℤ) : Homotopical (twisting K X e) :=
  fun _ _ f => Map.Quasi.twist (e := e) (s := e) (fun _ => rfl) (f := f)

end ModuleRep

variable (K X)

def SegalRep.twist (e : V → ℤ) : SegalRep K X ⥤ SegalRep (K.twist e) X :=
  lift _ (ModuleRep.twisting_homotopical K X e) (fun _ h => h.twist e)

end

end OAI.CategoryTheory.DG

/-! Twisting induces an equivalence on linear modules. Here we construct the inverse explicitly. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

/-! ## Cancellation coherence -/

def DGModule.cancelShiftQ {A : DG.DGCat} {s t : ℤ} (h : s+t = 0) (M : DGModule A) :
    (M.shiftQ t).shiftQ s ≅ M :=
  M.shiftQAdd h ≪≫ M.shiftQZero.symm

namespace TotalRep

variable {s t s' t' s'' t'' : ℤ} {X Y Z : TotalRep}

/-- Cancel two successive twists. -/
def cancelShiftQ (h : s+t = 0) (X : TotalRep) :
    shiftQ s (shiftQ t X) ⟶ X :=
  ⟨𝟙 _, (DGModule.cancelShiftQ h _).hom⟩

lemma cancelShiftQ_eq (h : s+t = 0) (X : TotalRep) :
    cancelShiftQ h X = (shiftQAdd h X).hom ≫ (shiftQZero X).inv := rfl

lemma cancelShiftQ_nat (h : s+t = 0) (h' : s'+t' = 0)
    (hs : s = s') (ht : t = t') (f : X ⟶ Y) :
    shiftQMap hs (shiftQMap ht f) ≫ cancelShiftQ h' Y =
    cancelShiftQ h X ≫ f := by
  rfl

private lemma cancelTensor (h : s+t = 0) (h' : s'+t' = 0) (h'' : s''+t'' = 0)
    (hs : s+s' = s'') (ht : t+t' = t'') (X Y : TotalRep) :
    (cancelShiftQ h X ⊗ₘ cancelShiftQ h' Y) =
      (shiftQTensor hs (shiftQ t X) (shiftQ t' Y)).hom ≫
      shiftQMap rfl (shiftQTensor ht X Y).hom ≫ cancelShiftQ h'' (X ⊗ Y) := by
  rw [← cancel_mono (shiftQZero (X ⊗ Y)).hom]
  simp only [cancelShiftQ_eq]
  rw [assoc, assoc, assoc, Iso.inv_hom_id, comp_id,
      ← shiftQTensor_zero, ← assoc, tensorHom_comp_tensorHom, assoc, assoc,
      Iso.inv_hom_id, Iso.inv_hom_id, comp_id, comp_id]
  exact shiftQTensor_add h h' h'' hs ht (add_zero 0) X Y

private lemma shiftQContract (s : ℤ) (f : X ⟶ Y) (i : Z ≅ Y) :
    shiftQMap (rfl (a := s)) (f ≫ i.inv) ≫ shiftQMap rfl i.hom =
      shiftQMap rfl f := by
  change shiftQMap rfl ((f ≫ i.inv) ≫ i.hom) = _
  rw [assoc, Iso.inv_hom_id, comp_id]

lemma cancelShiftQ_split (h : s+t = 0) (h' : s'+t' = 0) (h'' : s''+t'' = 0)
    (hs : s'' = s+s') (ht : t'' = t+t') (f : X ⟶ Y ⊗ Z) :
    cancelShiftQ h'' X ≫ f =
      shiftQSplit hs (shiftQSplit ht f) ≫
        (cancelShiftQ h Y ⊗ₘ cancelShiftQ h' Z) := by
  subst s'' t''
  rw [cancelTensor h h' h'' rfl rfl, shiftQ_split, shiftQ_split, assoc,
    Iso.inv_hom_id_assoc, ← assoc, shiftQContract, cancelShiftQ_nat]

lemma cancelShiftQ_unit (h : s+t = 0) (hs : s = 0) (ht : t = 0) (f : X ⟶ 𝟙_ TotalRep) :
    cancelShiftQ h X ≫ f = shiftQUnit hs (shiftQUnit ht f) := by
  rfl

variable {A B D : DG.DGCat} {M : DGModule A} {L : DGModule B} {R : DGModule D}
  {g : A ⟶ B ⊗ D}

lemma shiftQSplit_tensorArrow (h : t'' = t+t')
    (f : M ⟶ DGModule.restrict g (L.externalTensor R)) :
    shiftQSplit h (tensorArrow g f) = tensorArrow g (DGModule.shiftQSplit h f) := by
  rfl

lemma cancelShiftQ_tensorArrow (h : s+t = 0) (h' : s'+t' = 0) (h'' : s''+t'' = 0)
    (hs : s'' = s+s') (ht : t'' = t+t')
    (f : M ⟶ DGModule.restrict g (L.externalTensor R)) :
    cancelShiftQ h'' _ ≫ tensorArrow g f =
      tensorArrow g (DGModule.shiftQSplit hs (DGModule.shiftQSplit ht f)) ≫
        (cancelShiftQ h ⟨_, L⟩ ⊗ₘ cancelShiftQ h' ⟨_, R⟩) := by
  rw [cancelShiftQ_split h h' h'' hs ht, shiftQSplit_tensorArrow, shiftQSplit_tensorArrow]

end TotalRep

/-! ## Cancellation morphisms -/

variable {V : Type} {loose : Bool} {A : AlgebraDiagram V DG.DGCat} {s e : V → ℤ}
  {K : AlgebraRep A} {X : ModuleDiagram A loose}

private theorem endpointShift_add_eq_zero (h : ∀ v, s v + e v = 0) (x : VertexString V) :
    x.endpointShift s + x.endpointShift e = 0 := by
  unfold endpointShift
  rw [sub_add_sub_comm, h, h, sub_self]

namespace AlgebraRep

def untwist (h : ∀ v, s v + e v = 0) (K : AlgebraRep A) :
    (K.twist e).twist s ⟶ K where
  app x := (DGModule.cancelShiftQ (endpointShift_add_eq_zero h x) (K.obj x)).hom
  maps := {
    nat i := TotalRep.cancelShiftQ_nat (endpointShift_add_eq_zero h _) (endpointShift_add_eq_zero h _)
      (i.endpointShift s) (i.endpointShift e) (K.total.map i)
    split {x l r} p := TotalRep.cancelShiftQ_tensorArrow (endpointShift_add_eq_zero h l) (endpointShift_add_eq_zero h r)
      (endpointShift_add_eq_zero h x) (p.endpointShift s) (p.endpointShift e) (K.split p)
    unit v := TotalRep.cancelShiftQ_unit (endpointShift_add_eq_zero h _)
      (endpointShift_one s v) (endpointShift_one e v) (K.total.unit v)
  }

lemma untwist_weakEq (h : ∀ v, s v + e v = 0) (K : AlgebraRep A) :
    WeakEq (K.untwist h) :=
  fun x => WeakEq.iso (DGModule.cancelShiftQ (endpointShift_add_eq_zero h x) (K.obj x)).hom

end AlgebraRep

namespace ModuleRep

def untwist (h : ∀ v, s v + e v = 0) (M : ModuleRep K X) :
    Map (K.untwist h) X.refl ((M.twist e).twist s) M where
  app x := (DGModule.cancelShiftQ (h x.initial) (M.obj x)).hom
  maps := {
    nat i := TotalRep.cancelShiftQ_nat (h _) (h _)
      (congrArg s i.initial_eq) (congrArg e i.initial_eq) (M.total.map i)
    split {x l r} p := TotalRep.cancelShiftQ_tensorArrow (endpointShift_add_eq_zero h l) (h r.initial) (h x.initial)
      (p.take_endpointShift s) (p.take_endpointShift e) (M.split p)
  }

variable (K X)

def untwisting (h : ∀ v, s v + e v = 0) :
    ModuleRep (K.twist e) X ⥤ ModuleRep K X :=
  twisting _ _ s ⋙ pushCoeff X (K.untwist h)

lemma untwisting_homotopical (h : ∀ v, s v + e v = 0) :
    Homotopical (untwisting K X h) :=
  fun _ _ _ t => pushCoeff_homotopical X (K.untwist h) (twisting_homotopical _ _ s t)

lemma segal_untwisting (h : ∀ v, s v + e v = 0)
    {M : ModuleRep (K.twist e) X} (t : M.Segal) : ((untwisting K X h).obj M).Segal :=
  (t.twist s).changeCoeff (K.untwist_weakEq h)

def untwistLeft (h : ∀ v, s v + e v = 0) :
    twisting K X e ⋙ untwisting K X h ⟶ 𝟭 _ where
  app M := changeCoeffFactor (K.untwist h) K.refl (M.untwist h)
  naturality _ _ _ := by rfl

lemma untwistLeft_weakEq (h : ∀ v, s v + e v = 0) (M : ModuleRep K X) :
    WeakEq ((untwistLeft K X h).app M) :=
  fun x => WeakEq.iso (DGModule.cancelShiftQ (h x.initial) (M.obj x)).hom

private theorem rightCancel (h : ∀ v, s v + e v = 0) (v : V) :
    e v + s v = 0 :=
  (add_comm _ _).trans (h v)

def cancelRight (h : ∀ v, s v + e v = 0) (M : ModuleRep (K.twist e) X) :
    Map ((K.twist e).untwist (rightCancel h)) X.refl
      ((M.twist s).twist e)
      (((untwisting K X h).obj M).twist e) :=
  Map.twist (fun _ => rfl) ((M.twist s).changeCoeffMap (K.untwist h))

lemma cancelRight_op (h : ∀ v, s v + e v = 0) (M : ModuleRep (K.twist e) X) :
    (cancelRight K X h M).Cocartesian :=
  fun x => RepLift.Cocartesian.ofIso (𝟙 (((M.twist s).twist e).total.obj x))

def untwistRight (h : ∀ v, s v + e v = 0) :
    untwisting K X h ⋙ twisting K X e ⟶ 𝟭 _ where
  app M := (cancelRight_op K X h M).test (K.twist e).refl X.refl
    (M.untwist (rightCancel h)) (fun _ => rfl)
    (fun x => (DGModule.cancelShiftQ (rightCancel h x.initial) (M.obj x)).hom)
    (fun _ => by rfl)
  naturality _ _ _ := by rfl

lemma untwistRight_weakEq (h : ∀ v, s v + e v = 0) (M : ModuleRep (K.twist e) X) :
    WeakEq ((untwistRight K X h).app M) :=
  fun x => WeakEq.iso (DGModule.cancelShiftQ (rightCancel h x.initial) (M.obj x)).hom

end ModuleRep

/-! ## Equivalence on `SegalRep` -/

namespace SegalRep

private def liftCancelIso {L : AlgebraRep A}
    {F : ModuleRep K X ⥤ ModuleRep L X} {G : ModuleRep L X ⥤ ModuleRep K X}
    (dF : Homotopical F) (pF : ∀ ⦃M : ModuleRep K X⦄, M.Segal → (F.obj M).Segal)
    (dG : Homotopical G) (pG : ∀ ⦃M : ModuleRep L X⦄, M.Segal → (G.obj M).Segal)
    (a : F ⋙ G ⟶ 𝟭 _) (w : ∀ M, WeakEq (a.app M)) :
    lift F dF pF ⋙ lift G dG pG ≅ 𝟭 (SegalRep K X) :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _ (w M.raw).isoHo)
    (by
      intro M N f
      apply ObjectProperty.hom_ext
      refine Ho.naturality (dF.lift ⋙ dG.lift) (𝟭 _)
        (fun P => ho (a.app P)) ?_ f.hom
      intro P Q g
      change dG.map (dF.map (ho g)) ≫ ho _ = ho _ ≫ ho g
      rw [dF.map_ho, dG.map_ho, ← ho_comp, ← ho_comp]
      exact congrArg ho (a.naturality g))

variable (K X)

def untwist (h : ∀ v, s v + e v = 0) :
    SegalRep (K.twist e) X ⥤ SegalRep K X :=
  lift _ (ModuleRep.untwisting_homotopical K X h)
    (fun _ => ModuleRep.segal_untwisting K X h)

def untwistLeft (h : ∀ v, s v + e v = 0) :
    twist K X e ⋙ untwist K X h ≅ 𝟭 _ :=
  liftCancelIso _ _ _ _ _ (ModuleRep.untwistLeft_weakEq K X h)

def untwistRight (h : ∀ v, s v + e v = 0) :
    untwist K X h ⋙ twist K X e ≅ 𝟭 _ :=
  liftCancelIso _ _ _ _ _ (ModuleRep.untwistRight_weakEq K X h)

instance (e : V → ℤ) : (twist K X e).IsEquivalence := by
  have h : ∀ v, (-e) v + e v = 0 := fun _ => neg_add_cancel _
  exact (CategoryTheory.Equivalence.mk (twist K X e) (untwist K X h)
    (untwistLeft K X h).symm (untwistRight K X h)).isEquivalence_functor

end SegalRep

end

end OAI.CategoryTheory.DG
