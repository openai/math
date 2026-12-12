import OAI.CategoryTheory.DG.Coend
import OAI.CategoryTheory.DG.DGModule.ProjectivelyCofibrant
import OAI.CategoryTheory.DG.TotalKernel.Diagonal

/-!
The balanced tensor product of DG modules preserves colimits in each variable and computes
evaluation against a corepresentable module.
-/

/-! Ordinary tensor product of dg modules. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann
variable {A B : DG.DGCat} (M : DGModule (opp.obj A)) (N : DGModule A)

/-- Tensor product over A. -/
def balancedTensor : Cochain := coend (N.externalTensor M)

namespace Grassmann

def balancedPair (a : A.Obj) (m : GrassmannFiber M a) (n : GrassmannFiber N a) :
    Grassmann (balancedTensor M N) :=
  coendι (N.externalTensor M) a (externalPair _ _ n m)

@[fun_prop] lemma evenLinear_balancedPair_left (a : A.Obj) (n : GrassmannFiber N a) :
    EvenLinear (fun m => balancedPair M N a m n) := by unfold balancedPair; point_rw

@[fun_prop] lemma evenLinear_balancedPair_right (a : A.Obj) (m : GrassmannFiber M a) :
    EvenLinear (balancedPair M N a m) := by unfold balancedPair; point_rw

@[simp] lemma transform_balancedPair (t : Symmetry) (a : A.Obj) (m) (n) :
    transform t (balancedPair M N a m n) = balancedPair M N a (transform t m) (transform t n) := by
  unfold balancedPair
  point_rw [transform_coendι, transform_externalPair]

lemma balancedPair_determining :
    Determining (fun p : Σ a : A.Obj, GrassmannFiber M a × GrassmannFiber N a =>
      balancedPair M N p.1 p.2.1 p.2.2) := by
  intro X f g hf hg h z
  unfold balancedPair at h
  refine coendι_ext (N.externalTensor M) hf hg ?_ z
  intro a
  exact externalPair_ext (hf.comp (evenLinear_coendι _ a)) (hg.comp (evenLinear_coendι _ a))
    (fun n m => h ⟨_, m, n⟩)

private lemma row_externalPair {a b} (x : GrassmannHom A a b) (n : GrassmannFiber N a)
    (m : GrassmannFiber M b) :
    act ((N.externalTensor M).row a) (op x) (externalPair N M n m) = externalPair N M n
      (act M (op x) m) :=
  (act_row (N.externalTensor M) a (op x) (externalPair N M n m)).trans
    ((act_externalPair (ident A a) (op x) n m).trans
      (congrArg (fun z => externalPair N M z (act M (op x) m)) (act_ident n)))

private lemma column_externalPair {a b} (x : GrassmannHom A a b) (n : GrassmannFiber N a)
    (m : GrassmannFiber M b) :
    act ((N.externalTensor M).column b) x (externalPair N M n m) = externalPair N M (act N x n) m :=
  (act_column (N.externalTensor M) b x (externalPair N M n m)).trans
    ((act_externalPair x (ident (opp.obj A) b) n m).trans
      (congrArg (fun z => externalPair N M (act N x n) z) (act_ident m)))

lemma balancedPair_balance {a b} (x : GrassmannHom A a b) (m : GrassmannFiber M b)
    (n : GrassmannFiber N a) :
    balancedPair M N a (act M (op x) m) n =
      balancedPair M N b m (act N x n) := by
  have e := coendι_balance (N.externalTensor M) x (externalPair N M n m)
  rw [row_externalPair M N x, column_externalPair M N x] at e
  exact e

variable {M N} {X : Cochain}

lemma balancedPair_ext {f g : Grassmann (balancedTensor M N) → Grassmann X}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ a m n, f (balancedPair M N a m n) = g (balancedPair M N a m n)) (z) :
    f z = g z :=
  balancedPair_determining M N hf hg (fun _ => h ..) z

lemma balancedPair_transform_ext {f g : Grassmann (balancedTensor M N) → Grassmann X}
    (t : Symmetry) (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ a m n, transform t (f (balancedPair M N a m n)) =
        g (balancedPair M N a (transform t m) (transform t n))) (z) :
    transform t (f z) = g (transform t z) :=
  Determining.transform_ext (balancedPair_determining M N) t hf hg
    (fun p => by rw [transform_balancedPair, h]) z

lemma balancedPair_external {Y : Cochain} (f : Grassmann X → Grassmann (balancedTensor M N) →
      Grassmann Y)
    (hf : ∀ x, EvenLinear (f x)) (h : ∀ a m n, EvenLinear (fun x => f x (balancedPair M N a m n)))
    (z) :
    EvenLinear (fun x => f x z) :=
  Determining.external (balancedPair_determining M N) f hf (fun _ => h ..) z

end Grassmann
namespace balancedTensor

section
variable {X : Cochain}
  (f : ∀ a : A.Obj, GrassmannFiber M a → GrassmannFiber N a → Grassmann X)
  (l : ∀ a n, EvenLinear (fun m => f a m n))
  (r : ∀ a m, EvenLinear (f a m))

def Balanced : Prop :=
  ∀ ⦃a b⦄ (x : GrassmannHom A a b) m n, f a (act M (op x) m) n = f b m (act N x n)

variable (h : balancedTensor.Balanced M N f)
include l r h

lemma exists_desc : ∃ g : Grassmann (balancedTensor M N) → Grassmann X, EvenLinear g ∧
    ∀ a m n, g (balancedPair M N a m n) = f a m n := by
  let g (a : A.Obj) : GrassmannFiber (N.externalTensor M) (a, a) → Grassmann X :=
    tensorLift (fun n m => f a m n) (r a) (l a)
  have s (a) : EvenLinear (g a) := evenLinear_tensorLift ..
  have e (a) (m : GrassmannFiber M a) (n : GrassmannFiber N a) :
      g a (externalPair N M n m) = f a m n := by
    unfold g Grassmann.externalPair; rw [tensorLift_pair]
  have d : coend.Balanced (N.externalTensor M) g := by
    intro a b x
    refine externalPair_ext ((s a).comp (evenLinear_act_right ..))
      ((s b).comp (evenLinear_act_right ..)) ?_
    intro n m
    rw [row_externalPair M N x, column_externalPair M N x]
    exact (e a _ _).trans ((h x m n).trans (e b _ _).symm)
  exact ⟨coend.desc (N.externalTensor M) g s d, coend.evenLinear_desc ..,
    fun a m n => (coend.desc_coendι _ g s d a _).trans (e a m n)⟩

def desc : Grassmann (balancedTensor M N) → Grassmann X :=
  (exists_desc M N f l r h).choose

@[fun_prop] lemma evenLinear_desc : EvenLinear (desc M N f l r h) :=
  (exists_desc M N f l r h).choose_spec.1

@[simp] lemma desc_balancedPair (a) (m) (n) :
    desc M N f l r h (balancedPair M N a m n) = f a m n :=
  (exists_desc M N f l r h).choose_spec.2 ..

variable (t : ∀ u a m n, transform u (f a m n) = f a (transform u m) (transform u n))
include t

def liftPairing : balancedTensor M N ⟶ X :=
  form (desc M N f l r h) (evenLinear_desc ..) (fun u =>
    balancedPair_transform_ext u (evenLinear_desc ..) (evenLinear_desc ..)
      (by intros; rw [desc_balancedPair, desc_balancedPair, t]))

@[simp] lemma liftPairing_balancedPair (a) (m) (n) :
    Grassmann.map (liftPairing M N f l r h t) (balancedPair M N a m n) = f a m n := by
  rw [liftPairing, map_form, desc_balancedPair]

end

variable {M N}

lemma ext {X : Cochain} {f g : balancedTensor M N ⟶ X}
    (h : ∀ a m n, Grassmann.map f (balancedPair M N a m n) = Grassmann.map g
        (balancedPair M N a m n)) : f = g :=
  faithful (balancedPair_ext (evenLinear_map _) (evenLinear_map _) h)

open DGModule

section
variable {P : DGModule (opp.obj B)} {Q : DGModule B}
  {F : A ⟶ B}
  (u : M ⟶ restrict (opp.map F) P)
  (v : N ⟶ restrict F Q)

def over : balancedTensor M N ⟶ balancedTensor P Q :=
  liftPairing M N (fun a m n => balancedPair P Q (F.obj a) (send u a m) (send v a n))
    (by point_rw) (by point_rw)
    (by
      intro a b x m n
      point_rw [send_over_act, via_opp_op, balancedPair_balance])
    (by intro t a m n; erw [transform_balancedPair, transform_send t u, transform_send t v])

lemma over_balancedPair (a) (m) (n) :
    Grassmann.map (over u v) (balancedPair M N a m n) =
      balancedPair P Q (F.obj a) (send u a m) (send v a n) := by
  erw [over, liftPairing_balancedPair]

end

variable {M' : DGModule (opp.obj A)} {N' : DGModule A}

def map (u : M ⟶ M') (v : N ⟶ N') : balancedTensor M N ⟶ balancedTensor M' N' :=
  over (P := M') (Q := N') (F := 𝟙 A) u v

@[simp] lemma map_balancedPair (u : M ⟶ M') (v : N ⟶ N') (a) (m) (n) :
    Grassmann.map (balancedTensor.map u v) (balancedPair M N a m n) =
      balancedPair M' N' a (send u a m) (send v a n) :=
  over_balancedPair (P := M') (Q := N') (F := 𝟙 A) u v a m n

@[simp] lemma map_id : balancedTensor.map (𝟙 M) (𝟙 N) = 𝟙 _ :=
  balancedTensor.ext (by set_option backward.isDefEq.respectTransparency false in simp)

lemma map_comp {M'' : DGModule (opp.obj A)} {N'' : DGModule A}
    (u : M ⟶ M') (u' : M' ⟶ M'') (v : N ⟶ N') (v' : N' ⟶ N'') :
    balancedTensor.map (u ≫ u') (v ≫ v') = balancedTensor.map u v ≫ balancedTensor.map u' v' :=
  balancedTensor.ext (by set_option backward.isDefEq.respectTransparency false in simp)

end balancedTensor

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

namespace balancedTensor
variable {A : DG.DGCat} {M M' : DGModule (opp.obj A)} {N N' : DGModule A}

def left (M : DGModule (opp.obj A)) : DGModule A ⥤ Cochain where
  obj := balancedTensor M
  map := balancedTensor.map (𝟙 M)
  map_id _ := balancedTensor.map_id
  map_comp _ _ := by rw [← balancedTensor.map_comp,Category.id_comp]

def right (N : DGModule A) : DGModule (opp.obj A) ⥤ Cochain where
  obj M := balancedTensor M N
  map f := balancedTensor.map f (𝟙 N)
  map_id _ := balancedTensor.map_id
  map_comp _ _ := by rw [← balancedTensor.map_comp,Category.id_comp]

lemma map_boxVert (f : M ⟶ M') (g : N ⟶ N') :
    coend.map (externalMap g f) = balancedTensor.map f g := by
  refine balancedTensor.ext ?_
  intro a m n
  rw [map_balancedPair]
  unfold balancedPair
  rw [coend.map_coendι, send_boxVert]

lemma left_eq (M : DGModule (opp.obj A)) :
    balancedTensor.left M = externalTensorRight M ⋙ coend.functor A :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (map_boxVert _ _).symm)

lemma right_eq (N : DGModule A) :
    balancedTensor.right N = externalTensorLeft N ⋙ coend.functor A :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (map_boxVert _ _).symm)

instance (M : DGModule (opp.obj A)) : PreservesColimits (balancedTensor.left M) := by
  rw [left_eq]
  infer_instance

instance (N : DGModule A) : PreservesColimits (balancedTensor.right N) := by
  rw [right_eq]
  infer_instance

end balancedTensor

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

namespace balancedTensor
variable {A : DG.DGCat} (M : DGModule (opp.obj A)) (N : DGModule A)

/-- A left module can be used as right module over the opposite. -/
abbrev reflect : DGModule (opp.obj (opp.obj A)) :=
  restrict (oppSquare.inv.app A) N

lemma act_reflect {a b} (x : GrassmannHom (opp.obj A) a b) (n : GrassmannFiber N b) :
    act (reflect N) (op x) n = act N (unop x) n := by
  unfold reflect
  rw [act_restrict, via_oppSquare_inv, unop_op]

def swap : balancedTensor M N ⟶ balancedTensor (reflect N) M :=
  liftPairing M N (fun a m n => balancedPair (reflect N) M a n m)
    (by point_spine_rw) (by point_spine_rw)
    (by
      intro a b x m n
      dsimp only
      rw [← balancedPair_balance, act_reflect, unop_op])
    (by point_spine_rw [transform_balancedPair])

lemma swap_balancedPair (a) (m) (n) :
    Grassmann.map (swap M N) (balancedPair M N a m n) = balancedPair (reflect N) M a n m :=
  liftPairing_balancedPair ..

def unswap : balancedTensor (reflect N) M ⟶ balancedTensor M N :=
  liftPairing (reflect N) M (fun a n m => balancedPair M N a m n)
    (by point_spine_rw) (by point_spine_rw)
    (by
      intro a b x n m
      dsimp only
      rw [act_reflect, ← balancedPair_balance, op_unop])
    (by point_spine_rw [transform_balancedPair])

lemma unswap_balancedPair (a) (n) (m) :
    Grassmann.map (unswap M N) (balancedPair (reflect N) M a n m) = balancedPair M N a m n :=
  liftPairing_balancedPair ..

def swapIso : balancedTensor M N ≅ balancedTensor (reflect N) M where
  hom := swap M N
  inv := unswap M N
  hom_inv_id := balancedTensor.ext (by point_spine_rw [Grassmann.map_comp, Grassmann.map_id, swap_balancedPair, unswap_balancedPair])
  inv_hom_id := balancedTensor.ext (by point_spine_rw [Grassmann.map_comp, Grassmann.map_id, unswap_balancedPair, swap_balancedPair])

variable {M N}

lemma swap_natural {M' : DGModule (opp.obj A)} {N' : DGModule A}
    (f : M ⟶ M') (g : N ⟶ N') :
    balancedTensor.map f g ≫ swap M' N' = swap M N ≫ balancedTensor.map
      ((pull (oppSquare.inv.app A)).map g) f :=
  balancedTensor.ext
    (by point_spine_rw [Grassmann.map_comp, swap_balancedPair, map_balancedPair, send_pull_map])

def rightIso (N : DGModule A) : balancedTensor.right N ≅ balancedTensor.left (reflect N) :=
  NatIso.ofComponents (fun M => swapIso M N)
    (fun f => swap_natural f (𝟙 N))

end balancedTensor

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

namespace balancedTensor
variable {A : DG.DGCat}
section
variable (M : DGModule (opp.obj A)) (a : A.Obj)

def eval : balancedTensor M (corep a) ⟶ M.C a :=
  liftPairing M (corep a) (fun _ m x => act M (op x) m)
    (by point_spine_rw) (by point_spine_rw)
    (by intro i j x m n; point_spine_rw [act_y, op_mul, act_mul])
    (by point_spine_rw [transform_act, transform_op])

lemma eval_balancedPair (b : A.Obj) (m) (x) :
    Grassmann.map (eval M a) (balancedPair M (corep a) b m x) = act M (op x) m :=
  liftPairing_balancedPair ..

def includeY : M.C a ⟶ balancedTensor M (corep a) :=
  form (fun m => balancedPair M (corep a) a m (ident A a)) (by point_spine_rw)
    (by point_spine_rw [transform_balancedPair, transform_ident])

lemma point_includeY (m) :
    Grassmann.map (includeY M a) m = balancedPair M (corep a) a m (ident A a) :=
  map_form ..

def yonedaRight : balancedTensor M (corep a) ≅ M.C a where
  hom := eval M a
  inv := includeY M a
  hom_inv_id := balancedTensor.ext (by
    point_spine_rw [Grassmann.map_comp, Grassmann.map_id, eval_balancedPair, point_includeY, balancedPair_balance, act_y, mul_ident])
  inv_hom_id := faithful (by
    point_spine_rw [Grassmann.map_comp, Grassmann.map_id, point_includeY, eval_balancedPair, op_ident, act_ident])

end

variable (a : (opp.obj A).Obj) (N : DGModule A)

def yonedaLeft : balancedTensor (corep a) N ≅ N.C a :=
  swapIso _ _ ≪≫ yonedaRight (reflect N) a

lemma point_yonedaLeft_inv (n) :
    Grassmann.map (yonedaLeft a N).inv n = balancedPair (corep a) N a (ident (opp.obj A) a) n := by
  change Grassmann.map (includeY (reflect N) a ≫ unswap (corep a) N) n = _
  point_spine_rw [Grassmann.map_comp, point_includeY, unswap_balancedPair]

end balancedTensor

end

end OAI.CategoryTheory.DG

/-! Tensoring a free module. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

namespace balancedTensor
variable {A : DG.DGCat} (M : DGModule (opp.obj A)) (a : A.Obj)

namespace Free

variable (X : Cochain)

def evalPair (b : A.Obj) (m : GrassmannFiber M b) :
    GrassmannFiber ((free a).obj X) b → Grassmann (M.C a ⊗ X) :=
  tensorLift (fun (x : GrassmannHom A a b) u => pair (act M (op x) m) u)
    (by point_spine_rw) (by point_spine_rw)

lemma evalPair_pair (b : A.Obj) (m : GrassmannFiber M b) (x : GrassmannHom A a b)
    (u : Grassmann X) :
    evalPair M a X b m (pair x u) = pair (act M (op x) m) u :=
  tensorLift_pair ..

@[fun_prop] lemma evenLinear_evalPair (b : A.Obj) (m : GrassmannFiber M b) :
    EvenLinear (evalPair M a X b m) :=
  evenLinear_tensorLift ..

lemma evenLinear_evalPair_left (b : A.Obj) (z) :
    EvenLinear (fun m => evalPair M a X b m z) :=
  pair_determining.external (evalPair M a X b) (evenLinear_evalPair M a X b)
    (by rintro ⟨x, u⟩; simp only [evalPair_pair]; point_spine_rw) z

def evalFree : balancedTensor M ((free a).obj X) ⟶ M.C a ⊗ X :=
  liftPairing M _ (evalPair M a X) (evenLinear_evalPair_left M a X) (evenLinear_evalPair M a X)
    (by
      intro b c x m
      apply Grassmann.pair_ext (by point_spine_rw) (by point_spine_rw)
      point_spine_rw [act_free, evalPair_pair, op_mul, act_mul])
    (by
      intro t b m
      apply pair_determining.transform_ext t (by point_spine_rw) (by point_spine_rw)
      point_spine_rw [evalPair_pair, transform_pair, transform_act, transform_op])

lemma evalFree_balancedPair (b : A.Obj) (m : GrassmannFiber M b) (x : GrassmannHom A a b)
    (u : Grassmann X) :
    Grassmann.map (evalFree M a X) (balancedPair M ((free a).obj X) b m (pair x u)) =
      pair (act M (op x) m) u := by
  rw [evalFree, liftPairing_balancedPair, evalPair_pair]

def insertFree : M.C a ⊗ X ⟶ balancedTensor M ((free a).obj X) :=
  pairingMap (fun m u => balancedPair M ((free a).obj X) a m (pair (ident A a) u))
    (by point_spine_rw) (by point_spine_rw)
      (by point_spine_rw [transform_balancedPair, transform_pair, transform_ident])

lemma insertFree_pair (m : GrassmannFiber M a) (u : Grassmann X) :
    Grassmann.map (insertFree M a X) (pair m u) =
      balancedPair M ((free a).obj X) a m (pair (ident A a) u) :=
  map_pairingMap ..

def freeIso : balancedTensor M ((free a).obj X) ≅ M.C a ⊗ X where
  hom := evalFree M a X
  inv := insertFree M a X
  hom_inv_id := balancedTensor.ext (by
    intro b m
    apply Grassmann.pair_ext (by point_spine_rw) (by point_spine_rw)
    point_spine_rw [Grassmann.map_comp, Grassmann.map_id, evalFree_balancedPair, insertFree_pair, balancedPair_balance,
      act_free, mul_ident])
  inv_hom_id := hom_pair_ext
    (by point_spine_rw [Grassmann.map_comp, Grassmann.map_id, insertFree_pair, evalFree_balancedPair, op_ident, act_ident])

lemma evalFree_natural {M M' : DGModule (opp.obj A)} {X Y : Cochain}
    (f : M ⟶ M') (g : X ⟶ Y) :
    balancedTensor.map f ((free a).map g) ≫ evalFree M' a Y =
      evalFree M a X ≫ ((ev (A := opp.obj A) a).map f ⊗ₘ g) :=
  balancedTensor.ext (by
    intro b m
    apply Grassmann.pair_ext (by point_spine_rw) (by point_spine_rw)
    point_spine_rw [Grassmann.map_comp, map_balancedPair, send_free, evalFree_balancedPair, map_tensorHom, map_send, send_act])

end Free

def leftFreeIso : free a ⋙ balancedTensor.left M ≅ tensorLeft (M.C a) :=
  NatIso.ofComponents (Free.freeIso M a)
    (fun g => Free.evalFree_natural a (𝟙 M) g)

def rightFreeIso (N : DGModule A) (a : (opp.obj A).Obj) :
    free a ⋙ balancedTensor.right N ≅ tensorLeft (N.C a) :=
  Functor.isoWhiskerLeft _ (rightIso N) ≪≫ leftFreeIso (reflect N) a

end balancedTensor

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

namespace ProjectiveTensor
variable {A : DG.DGCat}

lemma initial_chain {X : Cochain} (h : IsInitial X) : Chains.Acyclic X :=
  Chains.acyclic_of_zero ((IsZero.iff_id_eq_zero _).mpr (h.hom_ext _ _))

def Acyclic (M : DGModule A) : Prop := ∀ a, Chains.Acyclic (M.C a)

lemma acyclic_initial : Acyclic (⊥_ (DGModule A)) :=
  fun a => initial_chain (initialIsInitial.isInitialObj (ev a) _)

lemma weakEq_acyclic {M N : DGModule A} {f : M ⟶ N} (w : WeakEq f) :
    Acyclic M ↔ Acyclic N :=
  forall_congr' (fun a => Chains.weakEq_acyclic (w a))

variable (T : DGModule A ⥤ Cochain) [PreservesColimits T]

lemma acyclic_of_free (p : PreservesCof T)
    (h : ∀ a X, Chains.Acyclic (T.obj ((free a).obj X)))
    {M : DGModule A} (m : ProjectivelyCofibrant M) : Chains.Acyclic (T.obj M) := by
  have u : cof _ ≤ (cof _ ⊓ equivs _).inverseImage T :=
    generated (cellular_trivial.pull (PreservesConnectedColimits.of_preserves T))
      (fun a _ _ _ k => ⟨p.map ((DGModule.preservesCof_free a).map k),
        Chains.weakEq_of_acyclic _ (h a _) (h a _)⟩)
  exact (Chains.weakEq_acyclic (u (initial.to M) ((free_iff _).mpr m)).2).mp
    (initial_chain (initialIsInitial.isInitialObj T _))

lemma homotopical_of_acyclic (p : PreservesCof T)
    (h : ∀ M, Acyclic M → Chains.Acyclic (T.obj M)) : Homotopical T := by
  intro M N f w
  obtain ⟨P, i, q, -, ci, tq⟩ := MorphismProperty.factorizationData (cof _) (trivialFib _)
    (0 : M ⟶ ⊥_ _)
  have d := (weakEq_acyclic (trivialFib_weakEq tq)).mpr acyclic_initial
  have s := IsPushout.of_hasPushout i f
  have d' := (weakEq_acyclic (LeftProper.cobase s ci w)).mp d
  have := (Chains.cof_iff _).mp (p.map ci)
  exact (Chains.push_weakEq (s.map T)).mpr
    (Chains.weakEq_of_acyclic _ (h _ d) (h _ d'))

lemma preservesCof_l (X : Cochain) : PreservesCof (tensorLeft X) := by
  intro _ _ f k
  have := (Chains.cof_iff f).mp k
  exact (Chains.cof_iff ((tensorLeft X).map f)).mpr (by infer_instance)

lemma preservesTrivialCof_l (X : Cochain) : PreservesTrivialCof (tensorLeft X) :=
  ⟨preservesCof_l X, fun _ _ f k =>
    ⟨(preservesCof_l X).map k.1, Tensor.quasi X.id f (WeakEq.id X) k.2⟩⟩

lemma acyclic_tensor {X : Cochain} (h : Chains.Acyclic X) (Y : Cochain) :
    Chains.Acyclic (X ⊗ Y) := by
  have w := Chains.weakEq_of_acyclic (initial.to X) (initial_chain initialIsInitial) h
  have v : WeakEq ((tensorRight Y).map (initial.to X)) :=
    Tensor.quasi (initial.to X) Y.id w (WeakEq.id Y)
  exact (Chains.weakEq_acyclic v).mp (initial_chain
    (initialIsInitial.isInitialObj (tensorRight Y) _))

end ProjectiveTensor

namespace balancedTensor
variable {A : DG.DGCat} (M : DGModule (opp.obj A)) (N : DGModule A)

lemma preservesTrivialCof_left : PreservesTrivialCof (balancedTensor.left M) :=
  preservesTrivialCof_of_free (PreservesConnectedColimits.of_preserves _)
    (fun a => (ProjectiveTensor.preservesTrivialCof_l _).iso (leftFreeIso M a).symm)

lemma preservesTrivialCof_right : PreservesTrivialCof (balancedTensor.right N) :=
  (preservesTrivialCof_left _).iso (rightIso N).symm

variable {M N}

lemma homotopical_left_of_hp (m : ProjectivelyCofibrant M) : Homotopical (balancedTensor.left M) :=
  ProjectiveTensor.homotopical_of_acyclic _ (preservesTrivialCof_left M).preservesCof (fun N d =>
    ProjectiveTensor.acyclic_of_free _ (preservesTrivialCof_right N).preservesCof
      (fun a X => (Chains.weakEq_acyclic (WeakEq.iso ((rightFreeIso N a).app X).hom)).mpr
        (ProjectiveTensor.acyclic_tensor (d a) X)) m)

lemma homotopical_right_of_hp (n : ProjectivelyCofibrant N) :
    Homotopical (balancedTensor.right N) :=
  ProjectiveTensor.homotopical_of_acyclic _ (preservesTrivialCof_right N).preservesCof (fun M d =>
    ProjectiveTensor.acyclic_of_free _ (preservesTrivialCof_left M).preservesCof
      (fun a X => (Chains.weakEq_acyclic (WeakEq.iso ((leftFreeIso M a).app X).hom)).mpr
        (ProjectiveTensor.acyclic_tensor (d a) X)) n)

lemma weakEq_left {N' : DGModule A} (m : ProjectivelyCofibrant M) {g : N ⟶ N'} (h : WeakEq g) :
    WeakEq (balancedTensor.map (𝟙 M) g) :=
  homotopical_left_of_hp m h

lemma weakEq_right {M' : DGModule (opp.obj A)} (n : ProjectivelyCofibrant N) {f : M ⟶ M'}
    (h : WeakEq f) :
    WeakEq (balancedTensor.map f (𝟙 N)) :=
  homotopical_right_of_hp n h

end balancedTensor

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

variable {A B : DG.DGCat}

def DGModule.revDiag (A : DG.DGCat) : DGModule (opp.obj (A ⊗ opp.obj A)) :=
  restrict (Functor.OplaxMonoidal.δ opp _ _) (TotalKernel.diagonal (opp.obj A))

namespace Grassmann
variable {a b a' b' : A.Obj}

lemma act_revDiag (x : GrassmannHom A a a') (y : GrassmannHom A b' b) (k : GrassmannHom A a' b') :
    act (revDiag A) (op (tensorHom x (op y))) k = y ⋄ₛ k ⋄ₛ x := by
  change act (revDiag A) (op (tensorHom x (op y))) (op k) = op (y ⋄ₛ k ⋄ₛ x)
  unfold revDiag
  point_spine_rw [act_restrict, via_oppTensor_inv, TotalKernel.act_diagonal, op_mul, unop_op, Grassmann.mul_assoc]

end Grassmann

namespace balancedTensor

variable (M : DGModule (A ⊗ opp.obj A))

namespace Trace

variable {a b : A.Obj}

def capTrace : balancedTensor (revDiag A) M ⟶ coend M :=
  liftPairing (revDiag A) M
    (fun p k m => coendι M p.2 (act (M.column p.2) k m))
    (by point_spine_rw) (by point_spine_rw)
    (by
      rintro ⟨a, b⟩ ⟨c, d⟩ z k m
      revert z
      refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
      intro x y'
      obtain ⟨y, rfl⟩ := op_bijective.surjective y'
      point_spine_rw [act_revDiag, act_tensorHom', act_mul, Grassmann.commute, coendι_balance])
    (by point_spine_rw [transform_coendι, transform_act])

lemma capTrace_balancedPair (k : GrassmannHom A a b) (m : GrassmannFiber M (a, b)) :
    Grassmann.map (capTrace M) (balancedPair (revDiag A) M (a, b) k m) =
      coendι M b (act (M.column b) k m) :=
  liftPairing_balancedPair ..

lemma diagonal_col (k : GrassmannHom A a b) (m : GrassmannFiber M (a, b)) :
    balancedPair (revDiag A) M (b, b) (ident A b) (act (M.column b) k m) =
      balancedPair (revDiag A) M (a, b) k m := by
  rw [act_column, ← op_ident, ← balancedPair_balance, act_revDiag, ident_mul, ident_mul]

lemma diagonal_row (k : GrassmannHom A a b) (m : GrassmannFiber M (a, b)) :
    balancedPair (revDiag A) M (a, a) (ident A a) (act (M.row a) (op k) m) =
      balancedPair (revDiag A) M (a, b) k m := by
  point_spine_rw [act_row, ← balancedPair_balance, act_revDiag, ident_mul, mul_ident]

def uncapTrace : coend M ⟶ balancedTensor (revDiag A) M :=
  coend.liftPairing M
    (fun a => balancedPair (revDiag A) M (a, a) (ident A a))
    (by point_spine_rw)
    (by intro a b x m; point_spine_rw [diagonal_row, diagonal_col])
    (by point_spine_rw [transform_balancedPair, transform_ident])

lemma uncapTrace_close (a) (m) :
    Grassmann.map (uncapTrace M) (coendι M a m) =
      balancedPair (revDiag A) M (a, a) (ident A a) m :=
  coend.liftPairing_coendι ..

end Trace
open Trace

def revDiagIso : balancedTensor (revDiag A) M ≅ coend M where
  hom := capTrace M
  inv := uncapTrace M
  hom_inv_id := balancedTensor.ext (by
    rintro ⟨a, b⟩ k m
    point_spine_rw [Grassmann.map_comp, Grassmann.map_id, capTrace_balancedPair, uncapTrace_close, diagonal_col])
  inv_hom_id := coend.ext (by point_spine_rw [Grassmann.map_comp, Grassmann.map_id, uncapTrace_close, capTrace_balancedPair, act_ident])

lemma revDiag_close (a) (m) :
    Grassmann.map (revDiagIso M).inv (coendι M a m) =
      balancedPair (revDiag A) M (a, a) (ident A a) m :=
  uncapTrace_close ..

end balancedTensor

def DGModule.revDiagOver (F : A ⟶ B) :
    revDiag A ⟶ restrict (opp.map (F ⊗ₘ opp.map F)) (revDiag B) :=
  assemble (M := revDiag A) (N := restrict (opp.map (F ⊗ₘ opp.map F)) (revDiag B))
    (fun p => viaHom F p.1 p.2) (by
      rintro ⟨a, b⟩ ⟨c, d⟩ z k
      change via F (act (revDiag A) z k) = act (restrict (opp.map (F ⊗ₘ opp.map F)) (revDiag B)) z
        (via F k)
      obtain ⟨z, rfl⟩ := op_bijective.surjective z
      revert z
      refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
      intro x y
      obtain ⟨y, rfl⟩ := op_bijective.surjective y
      point_spine_rw [act_revDiag, via_mul, act_restrict, via_opp_op, via_tensorHom])

lemma Grassmann.send_revDiagOver (F : A ⟶ B) {a b} (k : GrassmannHom A a b) :
    send (revDiagOver F) (a, b) k = via F k := rfl

namespace coend

variable {M : DGModule (A ⊗ opp.obj A)} {N : DGModule (B ⊗ opp.obj B)}
    (F : A ⟶ B)
    (f : M ⟶ restrict (F ⊗ₘ opp.map F) N)

def over : coend M ⟶ coend N :=
  (balancedTensor.revDiagIso M).inv ≫
    balancedTensor.over (revDiagOver F) f ≫
    (balancedTensor.revDiagIso N).hom

lemma over_coendι (a) (m) :
    Grassmann.map (over F f) (coendι M a m) =
      coendι N (F.obj a) (send f (a, a) m) := by
  unfold over
  rw [Grassmann.map_comp, balancedTensor.revDiag_close, Grassmann.map_comp,
      balancedTensor.over_balancedPair,
    send_revDiagOver, via_ident]
  erw [← balancedTensor.revDiag_close N (F.obj a), Grassmann.map_inv_hom]

end coend

end

end OAI.CategoryTheory.DG
