import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.LowArity
import OAI.CategoryTheory.DG.SeamRigidity
import OAI.Geometry.ExoticSphere.PageEstimates.CompletedBaseChange

/-!
A Beck–Chevalley square on seam labels extends to the comparison of the left and right actions.
-/

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.LiftedAction

noncomputable section

open _root_.CategoryTheory OperadicCorrespondence OAI.Geometry.ExoticSphere.PageEstimates
  Morita.BundledCategory DG

section
variable {C : Type*} [SubstitutionSystem C] {F : SplitDiagram (TermContext C) DG.DGCat}
  (Z : LiftedAction F)

lemma morita (c : C) : DGCat.MoritaEquivalence (Z.inc (atom c)) :=
  ⟨Z.fullyFaithful _, by
    intro M h a
    obtain ⟨b, rfl⟩ := Z.all c a
    exact h b⟩

variable {D : Type*} [SubstitutionSystem D] {p : D → C} (r : SubstitutionMap p)
    {a b c d : D}

abbrev unaryAlong (f : (atom a).env ⟶ (atom b).env) :=
  Z.actOnLabels (x := atom (p a)) (y := atom (p b)) (r.activeFunctor.map f)

lemma oneR_comp (f : (atom a).env ⟶ (atom b).env)
    (g : (atom b).env ⟶ (atom c).env) :
    Z.unaryAlong r f ≫ Z.unaryAlong r g = Z.unaryAlong r (f ≫ g) := by
  unfold unaryAlong
  erw [← Z.actOnLabels_comp, r.activeFunctor.map_comp]
  rfl

lemma oneR_inc (f : (atom a).env ⟶ (atom b).env) :
    Z.unaryAlong r f ≫ Z.inc (atom (p b)) =
      Z.inc (atom (p a)) ≫ (r.preservesSlots.toPreservesCuts.pullObj F).act f :=
  Z.actOnLabels_inc (x := atom (p a)) (y := atom (p b)) (r.activeFunctor.map f)

lemma beckChevalley_unaryAlong
    {f : (atom a).env ⟶ (atom b).env}
    {g : (atom a).env ⟶ (atom c).env}
    {h : (atom b).env ⟶ (atom d).env}
    {i : (atom c).env ⟶ (atom d).env}
    (sq : f ≫ h = g ≫ i)
    (bc : let P := r.preservesSlots.toPreservesCuts.pullObj F
          BeckChevalley (P.act f) (P.act g) (P.act h) (P.act i)) :
    BeckChevalley (Z.unaryAlong r f) (Z.unaryAlong r g) (Z.unaryAlong r h) (Z.unaryAlong r i) :=
  (BeckChevalley.morita_iff ⟨by rw [oneR_comp, oneR_comp, sq]⟩ bc.sq
    (Z.morita (p a)) (Z.morita (p b)) (Z.morita (p c)) (Z.morita (p d))
    (Z.oneR_inc r f) (Z.oneR_inc r g)
    (Z.oneR_inc r h) (Z.oneR_inc r i)).mpr bc

lemma mapClass_insertLeft
    (t : Contexts.nil.env ⟶ (atom a).env)
    (f : (atom a ++ atom b).env ⟶ (atom c).env)
    (w : (Contexts.nil ++ atom b).env ⟶ (atom a ++ atom b).env)
    (g : (atom b).env ⟶ (atom c).env)
    (z : Contexts.TensorSquare t (𝟙 _) w) (e : w ≫ f = g)
    (l : Z.contextAction.L (atom (p b))) :
    mapClass (Z.unaryAlong r g) l = (Z.contextAction.binaryAlong r f).mapBundledHom
      (.id (Z.contextAction.nullaryAlong r t)) l := by
  have zip : Contexts.TensorSquare (x := Contexts.nil) (x' := atom (p a)) (y := atom (p b))
      (r.activeFunctor.map t) (𝟙 _) (r.activeFunctor.map w) := by
    constructor
    · have h := congrArg r.functor.map z.l
      unfold Contexts.fst at h
      rw [Functor.map_comp, Functor.map_comp, r.toSelect, r.toSelect] at h
      exact h
    · have h := congrArg r.functor.map z.r
      unfold Contexts.snd at h
      rw [Functor.map_comp, Functor.map_comp, r.toSelect, r.toSelect,
        ActiveCat.underlying_id, r.functor.map_id] at h
      exact h
  have u := Z.contextAction.unzip zip Z.contextAction.root l
  have i : Z.contextAction.act (𝟙 _) l = l := Z.contextAction.id l
  have v : Z.contextAction.tensorObj Z.contextAction.root l = l := Z.contextAction.left l
  rw [i, v] at u
  unfold ContextAction.binaryAlong ContextAction.nullaryAlong
  erw [ContextAction.two_over, ContextAction.id_null, ← u, ContextAction.step]
  erw [← r.activeFunctor.map_comp w f, e]
  exact (inducedFunctor_over ..).symm

lemma mapClass_insertRight
    (t : Contexts.nil.env ⟶ (atom a).env)
    (f : (atom b ++ atom a).env ⟶ (atom c).env)
    (w : (atom b ++ Contexts.nil).env ⟶ (atom b ++ atom a).env)
    (g : (atom b).env ⟶ (atom c).env)
    (z : Contexts.TensorSquare (𝟙 _) t w) (e : w ≫ f = g)
    (l : Z.contextAction.L (atom (p b))) :
    mapClass (Z.unaryAlong r g) l = (Z.contextAction.binaryAlong r f).mapBundledHom l
      (.id (Z.contextAction.nullaryAlong r t)) := by
  have zip : Contexts.TensorSquare (y := Contexts.nil) (y' := atom (p a)) (x := atom (p b))
      (𝟙 _) (r.activeFunctor.map t) (r.activeFunctor.map w) := by
    constructor
    · have h := congrArg r.functor.map z.l
      unfold Contexts.fst at h
      rw [Functor.map_comp, Functor.map_comp, r.toSelect, r.toSelect,
        ActiveCat.underlying_id, r.functor.map_id] at h
      exact h
    · have h := congrArg r.functor.map z.r
      unfold Contexts.snd at h
      rw [Functor.map_comp, Functor.map_comp, r.toSelect, r.toSelect] at h
      exact h
  have u := Z.contextAction.unzip zip l Z.contextAction.root
  have i : Z.contextAction.act (𝟙 _) l = l := Z.contextAction.id l
  have v : Z.contextAction.tensorObj l Z.contextAction.root = l := Z.contextAction.right l
  rw [i, v] at u
  unfold ContextAction.binaryAlong ContextAction.nullaryAlong
  erw [ContextAction.two_over, ContextAction.id_null, ← u, ContextAction.step]
  erw [← r.activeFunctor.map_comp w f, e]
  exact (inducedFunctor_over ..).symm

end

open DG.SplitSeam DG.SplitSeam.Slot
variable {d : SplitSeam.{0}} {i : d.West} {j : d.East} {p : d.Node}

private def insertL (k : d.Key) (b : d.Slot) :
    ActiveCat.mk ctx⟦b⟧ ⟶ ActiveCat.mk ctx⟦k.slot, b⟧ :=
  contextHom⟦_, _ | .splitSeamKey _ k, .var _ 0⟧

private def insertR (b : d.Slot) (k : d.Key) :
    ActiveCat.mk ctx⟦b⟧ ⟶ ActiveCat.mk ctx⟦b, k.slot⟧ :=
  contextHom⟦_, _ | .var _ 0, .splitSeamKey _ k⟧

private lemma insertL_tensorMap (k : d.Key) (b : d.Slot) :
    Contexts.TensorSquare (x := Contexts.nil) (x' := atom k.slot) (y := atom b)
      (insertKey k) (𝟙 _) (insertL k b) := by
  constructor <;> apply SplitSeam.ext_arrow <;> intro j <;>
    obtain rfl : j = 0 := Fin.eq_zero j <;> rfl

private lemma insertR_tensorMap (b : d.Slot) (k : d.Key) :
    Contexts.TensorSquare (y := Contexts.nil) (y' := atom k.slot) (x := atom b)
      (𝟙 _) (insertKey k) (insertR b k) := by
  constructor <;> apply SplitSeam.ext_arrow <;> intro j <;>
    obtain rfl : j = 0 := Fin.eq_zero j <;> rfl

variable (x : d.WestMark i p) (y : d.EastMark j p)

private lemma insertL_act :
    insertL (.west x) (arrow p p) ≫ enterWest i p p = westAct x p := by
  apply ActiveCat.Hom.ext; apply SplitSeam.ext_arrow; intro j
  obtain rfl : j = 0 := Fin.eq_zero j
  rfl

private lemma insertR_act :
    insertR (arrow p p) (.east y) ≫ actEast j p p = eastAct p y := by
  apply ActiveCat.Hom.ext; apply SplitSeam.ext_arrow; intro j
  obtain rfl : j = 0 := Fin.eq_zero j
  rfl

private lemma square_joins (open_ : d.canJoin i j) :
    westAct x p ≫ eastJoin y open_ = eastAct p y ≫ westJoin x open_ := by
  apply ActiveCat.Hom.ext; apply SplitSeam.ext_arrow; intro j
  obtain rfl : j = 0 := Fin.eq_zero j
  rfl

variable {C : Type*} [SubstitutionSystem C] {F : SplitDiagram (TermContext C) DG.DGCat}

/-- `BeckChevalley` orientation we need. -/
def OnSeamLabels (P : SplitDiagram (TermContext d.Slot) DG.DGCat) (open_ : d.canJoin i j)
    (p : d.Node) :
    Prop :=
  ∀ (x : d.WestMark i p) (y : d.EastMark j p),
    BeckChevalley (P.act (westAct x p)) (P.act (eastAct p y))
      (P.act (eastJoin y open_)) (P.act (westJoin x open_))

theorem alive (Z' : LiftedAction F) {s : d.Slot → C} (r : SubstitutionMap s)
    (open_ : d.canJoin i j)
    (bc : OnSeamLabels (r.preservesSlots.toPreservesCuts.pullObj F) open_ p)
    (x : d.WestMark i p) (y : d.EastMark j p) :
    UncompletedBC (p := p) (Z'.contextAction.rightAction r i) (show {j' // d.canJoin i j'} from ⟨j,
          open_⟩)
      (Z'.contextAction.nullaryAlong (a := west i p) r (insertKey (.west x)))
      (Z'.contextAction.nullaryAlong (a := east j p) r (insertKey (.east y))) := by
  have q := Z'.beckChevalley_unaryAlong r (a := arrow p p) (b := west i p) (c := east j p)
    (d := Slot.join i j open_) (f := westAct x p) (g := eastAct p y)
    (h := eastJoin y open_) (i := westJoin x open_)
    (square_joins x y open_) (bc x y)
  refine ⟨_, _, _, _, q, funext ?_, funext ?_, funext ?_, funext ?_⟩
  · exact Z'.mapClass_insertLeft r (a := west i p) (b := arrow p p) (c := west i p)
      (insertKey (.west x)) (enterWest i p p) _ _
      (insertL_tensorMap (.west x) (arrow p p)) (insertL_act x)
  · exact Z'.mapClass_insertRight r (a := east j p) (b := arrow p p) (c := east j p)
      (insertKey (.east y)) (actEast j p p) _ _
      (insertR_tensorMap (arrow p p) (.east y)) (insertR_act y)
  · exact Z'.mapClass_insertRight r (a := east j p) (b := west i p) (c := Slot.join i j open_)
      (insertKey (.east y)) (join p open_) _ (eastJoin y open_)
      (insertR_tensorMap (west i p) (.east y)) rfl
  · exact Z'.mapClass_insertLeft r (a := west i p) (b := east j p) (c := Slot.join i j open_)
      (insertKey (.west x)) (join p open_) _ (westJoin x open_)
      (insertL_tensorMap (.west x) (east j p)) rfl

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.LiftedAction
