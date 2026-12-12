import OAI.CategoryTheory.DG.BalancedTensor

/-!
Convolution with a graph kernel gives the left adjoint to restriction of modules.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann
namespace DGModule

variable {A B : DG.DGCat} {a a' : A.Obj} {b b' b'' : B.Obj}
  (K : DGModule (B ⊗ opp.obj A)) (M : DGModule A)

namespace convolve

abbrev value (b : B.Obj) := balancedTensor (K.row b) M

def op (y : GrassmannHom B b b') : Grassmann (value K M b) → Grassmann (value K M b') :=
  balancedTensor.desc (K.row b) M (fun i k m =>
    balancedPair (K.row b') M i (act (K.column i) y k) m)
    (by point_spine_rw) (by point_spine_rw)
    (by
      intro i j x k m
      point_spine_rw [Grassmann.commute, balancedPair_balance])

lemma op_balancedPair (y : GrassmannHom B b b') (i : A.Obj) (k) (m) :
    convolve.op K M y (balancedPair _ _ i k m) =
      balancedPair (K.row b') M i (act (K.column i) y k) m := by
  erw [convolve.op, balancedTensor.desc_balancedPair]

@[fun_prop] lemma evenLinear_op (y : GrassmannHom B b b') : EvenLinear (convolve.op K M y) :=
  balancedTensor.evenLinear_desc ..

@[fun_prop] lemma evenLinear_corep (z : Grassmann (value K M b)) :
    EvenLinear (fun y : GrassmannHom B b b' => convolve.op K M y z) :=
  balancedPair_external (convolve.op K M) (convolve.evenLinear_op K M) (by
    intros; rw [show (fun y => convolve.op K M y (balancedPair _ _ _ _ _)) = _ from
      funext (fun y => op_balancedPair K M y _ _ _)]
    point_spine_rw) z

def action : Action B (value K M) where
  op := convolve.op K M
  evenLinear_left := evenLinear_corep K M
  evenLinear_right := convolve.evenLinear_op K M
  transform_op t y := balancedPair_transform_ext t (by point_spine_rw) (by point_spine_rw)
    (by intros; point_spine_rw [op_balancedPair, transform_balancedPair, transform_act])
  op_ident b := balancedPair_ext (by point_spine_rw) (by point_spine_rw)
    (by intros; point_spine_rw [op_balancedPair, act_ident])
  op_mul y x := balancedPair_ext (by point_spine_rw) (by point_spine_rw)
    (by intros; point_spine_rw [op_balancedPair, act_mul])

end convolve

abbrev convolve : DGModule B :=
  (convolve.action K M).rep

lemma act_convolve (y : GrassmannHom B b b') (i : A.Obj) (k) (m) :
    act (K.convolve M) y (balancedPair (K.row b) M i k m) =
      balancedPair (K.row b') M i (act (K.column i) y k) m :=
  ((convolve.action K M).act_rep _ _).trans (convolve.op_balancedPair ..)

lemma convolve_ext {N : DGModule B} {f g : K.convolve M ⟶ N}
    (h : ∀ b i k m, send f b (balancedPair (K.row b) M i k m) =
      send g b (balancedPair (K.row b) M i k m)) :
    f = g :=
  send_ext fun b => balancedPair_ext (evenLinear_send f b) (evenLinear_send g b) (h b)

namespace convolve

variable {M} {N P : DGModule A}

def map (f : M ⟶ N) : K.convolve M ⟶ K.convolve N :=
  assemble (fun b => balancedTensor.map (𝟙 (K.row b)) f) fun y =>
    balancedPair_ext (by point_spine_rw) (by point_spine_rw)
      (by intros; point_spine_rw [act_convolve, balancedTensor.map_balancedPair, send_id])

lemma send_map (f : M ⟶ N) (b i k m) :
    send (convolve.map K f) b (balancedPair (K.row b) M i k m) =
      balancedPair (K.row b) N i k (send f i m) :=
  (balancedTensor.map_balancedPair (𝟙 _) f i k m).trans (by erw [send_id])

end convolve

/-- Convolution functor associated to a kernel. -/
def convolveFunctor : DGModule A ⥤ DGModule B where
  obj := convolve K
  map := convolve.map K
  map_id _ := convolve_ext _ _ (by intros; point_spine_rw [send_id, convolve.send_map])
  map_comp _ _ := convolve_ext _ _ (by intros; point_spine_rw [send_comp, convolve.send_map])

end DGModule

end

end OAI.CategoryTheory.DG

/-! Left Kan extension of dg modules. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann

namespace DGModule

variable {A B : DG.DGCat} {a a' : A.Obj} {b b' : B.Obj}
  (F : A ⟶ B)

/-- Kernel of a DG functor. -/
def graph : DGModule (B ⊗ opp.obj A) :=
  restrict (B ◁ opp.map F) (TotalKernel.diagonal B)

lemma act_graph (y : GrassmannHom B b b') (x : GrassmannHom A a a')
    (k : GrassmannHom B (F.obj a') b) :
    act (graph F) (tensorHom y (op x)) k = y ⋄ₛ k ⋄ₛ via F x := by
  unfold graph
  point_spine_rw [act_restrict, via_whiskerLeft, via_opp_op, TotalKernel.act_diagonal, unop_op]

lemma graph_column (y : GrassmannHom B b b')
    (k : GrassmannHom B (F.obj a) b) :
    act ((graph F).column a) y k = y ⋄ₛ k := by
  erw [act_column, ← op_ident]
  refine (act_graph F y _ k).trans ?_
  rw [via_ident, mul_ident]

lemma graph_row (x : GrassmannHom A a a')
    (k : GrassmannHom B (F.obj a') b) :
    act ((graph F).row b) (op x) k = k ⋄ₛ via F x := by
  point_spine_rw [act_row, act_graph, ident_mul]

/-- Extension of scalars. -/
def push : DGModule A ⥤ DGModule B :=
  convolveFunctor (graph F)

variable (M : DGModule A)

/-- Generator of an extension of scalars. -/
def pushPair (a : A.Obj) (b : B.Obj)
    (k : GrassmannHom B (F.obj a) b) (m : GrassmannFiber M a) :
    GrassmannFiber ((push F).obj M) b :=
  balancedPair ((graph F).row b) M a k m

@[fun_prop] lemma evenLinear_pushPair_left (a b m) : EvenLinear (fun k => pushPair F M a b k m) :=
  evenLinear_balancedPair_left ((graph F).row b) M a m

@[fun_prop] lemma evenLinear_pushPair_right (a b k) : EvenLinear (pushPair F M a b k) :=
  evenLinear_balancedPair_right ..

@[simp] lemma transform_pushPair (t : Symmetry) (a b k m) :
    transform t (pushPair F M a b k m) = pushPair F M a b (transform t k) (transform t m) :=
  transform_balancedPair ..

@[simp] lemma act_pushPair (a) (y : GrassmannHom B b b') (k m) :
    act ((push F).obj M) y (pushPair F M a b k m) = pushPair F M a b' (y ⋄ₛ k) m :=
  (act_convolve (graph F) M y a k m).trans (by rw [graph_column]; rfl)

lemma pushPair_balance (x : GrassmannHom A a a') (b k m) :
    pushPair F M a b (k ⋄ₛ via F x) m = pushPair F M a' b k (act M x m) := by
  rw [← graph_row]
  exact balancedPair_balance ((graph F).row b) M x k m

variable {M}

@[simp] lemma push_map_pushPair {N : DGModule A} (f : M ⟶ N) (a b k m) :
    send ((push F).map f) b (pushPair F M a b k m) = pushPair F N a b k (send f a m) :=
  convolve.send_map (graph F) f b a k m

lemma pushPair_ext {X : Cochain} {f g : GrassmannFiber ((push F).obj M) b → Grassmann X}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ a k m, f (pushPair F M a b k m) = g (pushPair F M a b k m)) (z) :
    f z = g z :=
  balancedPair_ext (M := (graph F).row b) hf hg h z

lemma push_ext {N : DGModule B} {f g : (push F).obj M ⟶ N}
    (h : ∀ a b k m, send f b (pushPair F M a b k m) = send g b (pushPair F M a b k m)) :
    f = g :=
  send_ext fun b => pushPair_ext F (evenLinear_send f b) (evenLinear_send g b)
    (fun a => h a b)

variable (M)

namespace push

def openUnit : M ⟶ restrict F ((push F).obj M) :=
  moduleHom _ _ (fun a => pushPair F M a _ (ident B (F.obj a)))
    (by point_spine_rw)
    (by intros; point_spine_rw [transform_pushPair, transform_ident])
    (by
      intro a a' x m
      point_spine_rw [← pushPair_balance, act_restrict, act_pushPair, mul_ident, ident_mul])

lemma send_openUnit (a m) :
    send (openUnit F M) a m = pushPair F M a (F.obj a) (ident B _) m := by
  unfold openUnit; rw [send_moduleHom]
  point_spine_rw [← pushPair_balance, act_restrict, act_pushPair, mul_ident, ident_mul]

variable (N : DGModule B)

def foldApp (b) : ((push F).obj (restrict F N)).C b ⟶ N.C b :=
  balancedTensor.liftPairing ((graph F).row b) (restrict F N)
    (fun a k n => act N (a := F.obj a) (b := b) k n)
    (by point_spine_rw) (by point_spine_rw)
    (by intros a a' x; point_spine_rw [graph_row, act_mul, act_restrict])
    (by intros; point_spine_rw [transform_act])

lemma foldApp_pushPair (a b k n) :
    Grassmann.map (foldApp F N b) (pushPair F (restrict F N) a b k n) =
      act N k n := by
  unfold foldApp pushPair
  erw [balancedTensor.liftPairing_balancedPair]

def fold : (push F).obj (restrict F N) ⟶ N :=
  assemble (foldApp F N) (by
    intro b b' y
    apply pushPair_ext F (by point_spine_rw) (by point_spine_rw)
    point_spine_rw [act_pushPair, foldApp_pushPair, act_mul])

lemma fold_pushPair (a b k n) :
    send (fold F N) b (pushPair F (restrict F N) a b k n) = act N k n :=
  foldApp_pushPair ..

def unit : 𝟭 _ ⟶ push F ⋙ pull F where
  app := openUnit F
  naturality M M' f := by
    change f ≫ openUnit F M' = openUnit F M ≫ (pull F).map ((push F).map f)
    apply send_ext
    point_spine_rw [send_comp, send_pull_map, send_openUnit, push_map_pushPair]

lemma fold_pushPair_pull (a b k n) :
    send (fold F N) b (pushPair F ((pull F).obj N) a b k n) = act N k n :=
  fold_pushPair F N a b k n

def counit : pull F ⋙ push F ⟶ 𝟭 _ where
  app := fold F
  naturality N N' f := by
    change (push F).map ((pull F).map f) ≫ fold F N' = fold F N ≫ f
    apply push_ext F
    point_spine_rw [send_comp, push_map_pushPair, fold_pushPair_pull, send_act, send_pull_map]

end push

def pushPullAdj : push F ⊣ pull F where
  unit := push.unit F
  counit := push.counit F
  left_triangle_components M := by
    change (push F).map (push.openUnit F M) ≫ push.fold F _ = 𝟙 _
    apply push_ext F
    point_spine_rw [send_comp, push_map_pushPair, push.fold_pushPair, push.send_openUnit, act_pushPair, mul_ident, send_id]
  right_triangle_components N := by
    change push.openUnit F (restrict F N) ≫ (pull F).map (push.fold F N) = 𝟙 _
    apply send_ext
    point_spine_rw [send_comp, push.send_openUnit, send_pull_map, push.fold_pushPair, act_ident, send_id]

lemma push_unit (a m) :
    send ((pushPullAdj F).unit.app M) a m =
      pushPair F M a (F.obj a) (ident B _) m :=
  push.send_openUnit ..

lemma push_adjunct {N : DGModule B} (f : M ⟶ restrict F N) (a b k m) :
    send (((pushPullAdj F).homEquiv M N).symm f) b (pushPair F M a b k m) =
      act N k (send f a m) := by
  -- Explicit restriction, so normalize through fold.
  change send ((push F).map f ≫ push.fold F N) b _ = _
  point_spine_rw [send_comp, push_map_pushPair, push.fold_pushPair]

instance : (push F).IsLeftAdjoint := ⟨_, ⟨pushPullAdj F⟩⟩

lemma projCof_via_adjunction {L : DGModule A ⥤ DGModule B} {R : DGModule B ⥤ DGModule A}
    (adj : L ⊣ R) (right : ∀ {X Y} (p : X ⟶ Y), TrivialFibration p → TrivialFibration (R.map p))
    {M : DGModule A} (h : ProjectivelyCofibrant M) :
    ProjectivelyCofibrant (L.obj M) := by
  intro X Y p hp f
  obtain ⟨g, hg⟩ := h _ (right p hp) (adj.homEquiv _ _ f)
  refine ⟨(adj.homEquiv _ _).symm g, (adj.homEquiv _ _).injective ?_⟩
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, hg]

lemma ProjectivelyCofibrant.push {M : DGModule A} (h : ProjectivelyCofibrant M) :
    ProjectivelyCofibrant ((DGModule.push F).obj M) :=
  projCof_via_adjunction (pushPullAdj F) (fun _ => TrivialFibration.pull F) h

end DGModule

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

namespace DGModule

variable {A B : DG.DGCat} (F : A ⟶ B) (M : DGModule A) (a : A.Obj)

def rowArrow :
    corep (A := opp.obj A) a ⟶ (graph F).row (F.obj a) :=
  assemble (M := corep (A := opp.obj A) a) (N := (graph F).row (F.obj a))
    (fun b => viaHom F b a)
    (by
      intro b c x k
      change via F (unop (x ⋄ₛ k)) =
        act ((graph F).row (F.obj a)) x (via F (unop k))
      obtain ⟨u, rfl⟩ := op_bijective.surjective x
      point_spine_rw [graph_row, unop_mul, unop_op, via_mul])

lemma send_rowArrow (b) (k) :
    send (rowArrow F a) b k = via F (unop k) := rfl

lemma unit_via_balancedTensor :
    (ev a).map ((pushPullAdj F).unit.app M) =
      (balancedTensor.yonedaLeft (A := A) a M).inv ≫ balancedTensor.map (rowArrow F a) (𝟙 M) :=
  faithful (by
    point_spine_rw [map_send, push_unit, Grassmann.map_comp, balancedTensor.point_yonedaLeft_inv,
      balancedTensor.map_balancedPair, send_rowArrow, unop_ident, via_ident, send_id])

lemma ProjectivelyCofibrant.unit_at {M : DGModule A}
    (h : ∀ b, (F.map b a).QuasiIso) (m : ProjectivelyCofibrant M) :
    WeakEq ((ev a).map ((pushPullAdj F).unit.app M)) := by
  rw [unit_via_balancedTensor]
  exact (WeakEq.iso _).comp (balancedTensor.weakEq_right m (show WeakEq (rowArrow F a) from h))

lemma ProjectivelyCofibrant.weakEq_unit {M : DGModule A}
    (ff : ∀ x y, (F.map x y).QuasiIso) (m : ProjectivelyCofibrant M) :
    WeakEq ((pushPullAdj F).unit.app M) :=
  fun a => m.unit_at F a (fun b => ff b a)

end DGModule

end

end OAI.CategoryTheory.DG
