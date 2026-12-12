import OAI.CategoryTheory.DG.DGModule.ExternalTensor
import OAI.CategoryTheory.DG.Grassmann.Composition

/-!
A module over a tensor product is recovered from commuting actions of the two factors on its
envelope.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

abbrev GrassmannFiber {A : DG.DGCat} (M : DGModule A) (a : A.Obj) := Grassmann (M.C a)

namespace Grassmann
open DGModule

variable {A B C : DG.DGCat} {a b c : A.Obj} {M N P : DGModule A}

def act (M : DGModule A) (x : GrassmannHom A a b) (m : GrassmannFiber M a) : GrassmannFiber M b :=
  bi (M.act a b) x m

@[fun_prop] lemma evenLinear_act_left (m : GrassmannFiber M a) :
    EvenLinear (fun x : GrassmannHom A a b => act M x m) := evenLinear_bi_left _ _

@[fun_prop] lemma evenLinear_act_right (M : DGModule A) (x : GrassmannHom A a b) :
    EvenLinear (act M x) := evenLinear_bi_right _ _

@[simp] lemma transform_act (t : Symmetry) (x : GrassmannHom A a b) (m : GrassmannFiber M a) :
    transform t (act M x m) = act M (transform t x) (transform t m) := transform_bi ..

@[simp] lemma act_ident (m : GrassmannFiber M a) : act M (ident A a) m = m :=
  (left_unit_iff _ A.unit_deg).mpr (M.unit _) _

@[simp] lemma act_mul (y : GrassmannHom A b c) (x : GrassmannHom A a b) (m : GrassmannFiber M a) :
    act M (y ⋄ₛ x) m = act M y (act M x m) :=
  (assoc_iff ..).mpr (fun _ _ _ => (M.assoc' ..).symm) y x m

/-- Component of a module map. -/
def send (f : M ⟶ N) (a : A.Obj) (m : GrassmannFiber M a) : GrassmannFiber N a :=
  map ((ev a).map f) m

@[fun_prop] lemma evenLinear_send (f : M ⟶ N) (a : A.Obj) :
    EvenLinear (send f a) := evenLinear_map _

@[simp] lemma transform_send (t : Symmetry) (f : M ⟶ N) (a) (m) :
    transform t (send f a m) = send f a (transform t m) := transform_map ..

@[simp] lemma send_id (m : GrassmannFiber M a) : send (𝟙 M) a m = m := map_id _

@[simp] lemma send_comp (f : M ⟶ N) (g : N ⟶ P) (a) (m) :
    send (f ≫ g) a m = send g a (send f a m) :=
  map_comp ((ev a).map f) ((ev a).map g) _

lemma send_ext {f g : M ⟶ N} (h : ∀ a m, send f a m = send g a m) : f = g :=
  DGModule.Hom.ext fun a => faithful (h a)

private lemma naturalRight {X Y Z U V : Cochain} (p : Pairing X Y Z) (q : Pairing X U V)
    (f : Y ⟶ U) (g : Z ⟶ V) :
    (∀ x y, map g (bi p x y) = bi q x (map f y)) ↔
    (∀ x y, chainHom g (p.e x y) = q.e x (chainHom f y)) := by
  simpa only [map_id] using! pair_naturality_iff p q (𝟙 X) f g

@[simp] lemma send_act (f : M ⟶ N) (x : GrassmannHom A a b) (m) :
    send f b (act M x m) = act N x (send f a m) :=
  (naturalRight ..).mpr f.linear x m

section
variable (F : A ⟶ B) (G : B ⟶ C) {R S : DGModule B}

lemma act_restrict (R : DGModule B) (x : GrassmannHom A a b) (m) :
    act (restrict F R) x m = act R (via F x) m := by
  have h := pair_naturality_iff ((restrict F R).act a b) (R.act _ _) (viaHom F _ _) (𝟙 _) (𝟙 _)
  simpa only [map_id] using! h.mpr (by intros; rfl) x m

lemma send_pull_map (g : R ⟶ S) (a) (m) :
    send ((pull F).map g) a m = send g (F.obj a) m :=
  rfl

variable {F G}

lemma send_over_act (f : M ⟶ restrict F R) (x : GrassmannHom A a b) (m) :
    send f b (act M x m) = act R (via F x) (send f a m) := by
  rw [send_act, act_restrict]

end

/-- A module structure on given family of chain complexes. -/
structure Action (A : DG.DGCat) (L : A.Obj → Cochain) where
  op {a b : A.Obj} : GrassmannHom A a b → Grassmann (L a) → Grassmann (L b)
  evenLinear_left {a b : A.Obj} (m) : EvenLinear (fun x : GrassmannHom A a b => op x m)
  evenLinear_right {a b : A.Obj} (x : GrassmannHom A a b) : EvenLinear (op x)
  transform_op {a b : A.Obj} (t : Symmetry) (x : GrassmannHom A a b) (m) :
    transform t (op x m) = op (transform t x) (transform t m)
  op_ident (a : A.Obj) (m) : op (ident A a) m = m
  op_mul {a b c : A.Obj} (y : GrassmannHom A b c) (x : GrassmannHom A a b) (m) :
    op (y ⋄ₛ x) m = op y (op x m)

namespace Action
attribute [fun_prop] evenLinear_left evenLinear_right
variable {L : A.Obj → Cochain} (R : Action A L)

def raw (a b) : Pairing (A.homComplex a b) (L a) (L b) :=
  asPair (pairingMap R.op R.evenLinear_left R.evenLinear_right R.transform_op)

lemma bi_raw (x : GrassmannHom A a b) (m) :
    bi (R.raw a b) x m = R.op x m := by rw [raw,bi_asPair,map_pairingMap]

abbrev rep : DGModule A where
  C := L
  act := R.raw
  assoc' y x m := by
    refine ((assoc_iff ..).mp ?_ y x m).symm
    intro z w k
    rw [bi_raw, bi_raw, bi_raw]
    exact R.op_mul ..
  unit a := (left_unit_iff (R.raw a a) A.unit_deg).mp fun m => by
    rw [bi_raw]; exact R.op_ident a m

lemma act_rep (x : GrassmannHom A a b) (m) :
    act R.rep x m = R.op x m := R.bi_raw x m

end Action

/-- Map of modules given its fiber maps on complexes. -/
abbrev assemble
    (f : ∀ a, M.C a ⟶ N.C a)
    (h : ∀ {a b} (x : GrassmannHom A a b) (m),
        map (f b) (act M x m) = act N x (map (f a) m)) :
    M ⟶ N where
  app := f
  linear := (naturalRight ..).mp h

section
variable (M N)
    (f : ∀ a, GrassmannFiber M a → GrassmannFiber N a)
    (s : ∀ a, EvenLinear (f a))
    (t : ∀ a t m, transform t (f a m) = f a (transform t m))
    (h : ∀ {a b} (x : GrassmannHom A a b) m, f b (act M x m) = act N x (f a m))

include s t h

def moduleHom : M ⟶ N :=
  assemble (fun a => form (f a) (s a) (t a))
    (fun x m => by rw [map_form, map_form]; exact h x m)

@[simp] lemma send_moduleHom (a) (m) : send (moduleHom M N f s t h) a m = f a m :=
  @map_form _ _ (f a) (s a) (t a) m

end

lemma map_send (f : M ⟶ N) (a) (m) : map ((ev a).map f) m = send f a m := rfl

/-- Isomorphism of modules given fiber isomorphisms. -/
abbrev assembleIso (M N : DGModule A)
    (e : ∀ a, M.C a ≅ N.C a)
    (h : ∀ {a b} (x : GrassmannHom A a b) m,
      map (e b).hom (act M x m) = act N x (map (e a).hom m)) :
    M ≅ N where
  hom := assemble _ h
  inv := assemble (fun a => (e a).inv) fun {a b} x m => by
    rw [← map_hom_inv (e b) (act M x _), h, map_inv_hom]
  hom_inv_id := DGModule.Hom.ext fun a => (e a).hom_inv_id
  inv_hom_id := DGModule.Hom.ext fun a => (e a).inv_hom_id

end Grassmann

end

end OAI.CategoryTheory.DG

/-! Modules over tensor product of DG categories. Row and column restrictions. Constructor from
commuting pair of actions. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

variable {A B C D : DG.DGCat}
  {a a' a'' : A.Obj} {b b' b'' : B.Obj}

namespace Grassmann
open DGModule

abbrev alongA (A : DG.DGCat) (b : B.Obj) : A ⟶ A ⊗ B :=
  byHom (fun a => (a, b))
    (fun _ _ => form (fun x => tensorHom x (ident B b)) (evenLinear_tensorHom_left _)
      (by intros; simp))
    (fun _ => by rw [map_form]; exact ident_tensorHom.symm)
    (by intros; simp)

lemma via_alongA (b : B.Obj) (x : GrassmannHom A a a') :
    via (alongA A b) x = tensorHom x (ident B b) := @map_form _ _ _ _ (by intros; simp) _

abbrev alongB (a : A.Obj) (B : DG.DGCat) : B ⟶ A ⊗ B :=
  byHom (fun b => (a, b))
    (fun _ _ => form (fun y => tensorHom (ident A a) y) (evenLinear_tensorHom_right _)
      (by intros; simp))
    (fun _ => by rw [map_form]; exact ident_tensorHom.symm)
    (by intros; simp)

lemma via_alongB (a : A.Obj) (y : GrassmannHom B b b') :
    via (alongB a B) y = tensorHom (ident A a) y := @map_form _ _ _ _ (by intros; simp) _

end Grassmann

namespace DGModule
open Grassmann

variable (M : DGModule (A ⊗ B))

abbrev column (b : B.Obj) : DGModule A :=
  restrict (alongA A b) M

abbrev row (a : A.Obj) : DGModule B :=
  restrict (alongB a B) M

abbrev columnFunctor (A : DG.DGCat) (b : B.Obj) := pull (alongA A b)

abbrev rowFunctor (a : A.Obj) (B : DG.DGCat) := pull (alongB a B)

end DGModule

namespace Grassmann
open DGModule
variable (M : DGModule (A ⊗ B))

lemma act_column (b : B.Obj) (x : GrassmannHom A a a') (m) :
    act (M.column b) x m = act M (tensorHom x (ident B b)) m := by
  unfold column
  rw [act_restrict, via_alongA]

lemma act_row (a : A.Obj) (y : GrassmannHom B b b') (m) :
    act (M.row a) y m = act M (tensorHom (ident A a) y) m := by
  unfold row
  rw [act_restrict, via_alongB]

lemma act_tensorHom (x : GrassmannHom A a a') (y : GrassmannHom B b b') (m) :
    act M (tensorHom x y) m =
      act (M.column b') x (act (M.row a) y m) := by
  rw [act_column, act_row, ← act_mul, mul_tensorHom, ident_mul, mul_ident]

lemma act_tensorHom' (x : GrassmannHom A a a') (y : GrassmannHom B b b') (m) :
    act M (tensorHom x y) m =
      act (M.row a') y (act (M.column b) x m) := by
  rw [act_column, act_row, ← act_mul, mul_tensorHom, ident_mul, mul_ident]

lemma commute (x : GrassmannHom A a a') (y : GrassmannHom B b b') (m) :
    act (M.column b') x (act (M.row a) y m) =
      act (M.row a') y (act (M.column b) x m) :=
  (act_tensorHom M x y m).symm.trans (act_tensorHom' M x y m)

variable {M}

/-- A pair of commuting actions on complexes. -/
structure CommutingActions (A B : DG.DGCat) (L : A.Obj → B.Obj → Cochain) where
  col (b : B.Obj) : Action A (fun a => L a b)
  row (a : A.Obj) : Action B (L a)
  commute {a a' : A.Obj} {b b' : B.Obj} (x : GrassmannHom A a a') (y : GrassmannHom B b b') (m) :
    (col b').op x ((row a).op y m) = (row a').op y ((col b).op x m)

namespace CommutingActions
variable {L : A.Obj → B.Obj → Cochain}
  (R : CommutingActions A B L)
  {p q : (A ⊗ B).Obj}

def op (z : GrassmannHom (A ⊗ B) p q) (m : Grassmann (L p.1 p.2)) : Grassmann (L q.1 q.2) :=
  tensorLift (fun (x : GrassmannHom A p.1 q.1) (y : GrassmannHom B p.2 q.2) =>
    (R.col q.2).op x ((R.row p.1).op y m))
    (by intro; fun_prop)
    (fun x => ((R.col q.2).evenLinear_right x).comp ((R.row p.1).evenLinear_left m)) z

@[fun_prop] lemma evenLinear_left (m) :
    EvenLinear (fun z : GrassmannHom (A ⊗ B) p q => R.op z m) := by
  unfold op
  exact evenLinear_tensorLift ..

lemma op_tensorHom (x : GrassmannHom A a a') (y : GrassmannHom B b b') (m) :
    R.op (tensorHom x y) m = (R.col b').op x ((R.row a).op y m) := by
  unfold op tensorHom
  rw [tensorLift_pair]

@[fun_prop] lemma evenLinear_right (z : GrassmannHom (A ⊗ B) p q) :
    EvenLinear (R.op z) := by
  refine tensorHom_determining.external (fun m z => R.op z m) R.evenLinear_left ?_ z
  rintro ⟨x, y⟩
  simp only [op_tensorHom]
  exact ((R.col q.2).evenLinear_right x).comp ((R.row p.1).evenLinear_right y)

def action : Action (A ⊗ B) (fun p => L p.1 p.2) where
  op := R.op
  evenLinear_left := R.evenLinear_left
  evenLinear_right := R.evenLinear_right
  transform_op t z m := tensorHom_determining.transform_ext t (R.evenLinear_left m) (R.evenLinear_left _)
    (by
      rintro ⟨x, y⟩
      simp only [transform_tensorHom, op_tensorHom]
      rw [(R.col _).transform_op, (R.row _).transform_op]) z
  op_ident := by
    rintro ⟨a, b⟩ m
    rw [ident_tensorHom, op_tensorHom, Action.op_ident, Action.op_ident]
  op_mul w z m := by
    revert z; refine tensorHom_ext (by fun_prop) (by fun_prop) ?_
    intro x y
    revert w; refine tensorHom_ext (by fun_prop) (by fun_prop) ?_
    intro x' y'
    rw [mul_tensorHom, op_tensorHom, op_tensorHom, op_tensorHom, Action.op_mul, Action.op_mul,
      ← R.commute]

abbrev rep : DGModule (A ⊗ B) := R.action.rep

lemma act_rep (x : GrassmannHom A a a') (y : GrassmannHom B b b') (m) :
    act R.rep (tensorHom x y) m = (R.col b').op x ((R.row a).op y m) :=
  (R.action.act_rep _ _).trans (R.op_tensorHom x y m)

lemma act_rep_column (b : B.Obj) (x : GrassmannHom A a a') (m) :
    act (R.rep.column b) x m = (R.col b).op x m := by
  rw [act_column, act_rep, (R.row a).op_ident]

lemma act_rep_row (a : A.Obj) (y : GrassmannHom B b b') (m) :
    act (R.rep.row a) y m = (R.row a).op y m := by
  rw [act_row, act_rep, (R.col b').op_ident]

end CommutingActions

variable {N : DGModule (A ⊗ B)}

lemma natural_tensorHom (f : ∀ p, GrassmannFiber M p → GrassmannFiber N p)
    (hf : ∀ p, EvenLinear (f p))
    (h : ∀ {a a' b b'} (x : GrassmannHom A a a') (y : GrassmannHom B b b') (m),
        f _ (act M (tensorHom x y) m) = act N (tensorHom x y) (f _ m))
    {p q} (z : GrassmannHom (A ⊗ B) p q) (m) :
    f q (act M z m) = act N z (f p m) :=
  tensorHom_ext ((hf q).comp (evenLinear_act_left m)) (evenLinear_act_left _) (fun x y => h x y m) z

lemma natural_commutingActions (f : ∀ p, GrassmannFiber M p → GrassmannFiber N p)
    (hf : ∀ p, EvenLinear (f p))
    (col : ∀ {a a'} b (x : GrassmannHom A a a') (m),
        f (a', b) (act (M.column b) x m) = act (N.column b) x (f (a, b) m))
    (row : ∀ a {b b'} (y : GrassmannHom B b b') (m),
        f (a, b') (act (M.row a) y m) = act (N.row a) y (f (a, b) m))
    {p q} (z : GrassmannHom (A ⊗ B) p q) (m) :
    f q (act M z m) = act N z (f p m) :=
  natural_tensorHom f hf (fun x y m => by rw [act_tensorHom, act_tensorHom, col, row]) z m

end Grassmann

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

namespace Grassmann
variable {A : DG.DGCat}

lemma send_moduleHom_raw (M N : DGModule A)
    (f : ∀ a, GrassmannFiber M a → GrassmannFiber N a)
    (s : ∀ a, EvenLinear (f a))
    (t : ∀ a t m, transform t (f a m) = f a (transform t m))
    (h : ∀ {a b} (x : GrassmannHom A a b) m, f b (act M x m) = act N x (f a m))
    (a) (m) :
    send (@moduleHom _ M N f s t (@h)) a m = f a m :=
  send_moduleHom M N f s t h a m

end Grassmann

end

end OAI.CategoryTheory.DG

/-! Box products of modules. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

namespace Grassmann
open DGModule

variable {A B C D : DG.DGCat}
  {a a' : A.Obj} {b b' : B.Obj}
  {M : DGModule A} {N : DGModule B} {P : DGModule C} {Q : DGModule D}

def externalPair (M : DGModule A) (N : DGModule B) {a : A.Obj} {b : B.Obj}
    (m : GrassmannFiber M a) (n : GrassmannFiber N b) : GrassmannFiber (M.externalTensor N)
      (a, b) := pair m n

@[fun_prop] lemma evenLinear_externalPair_left (M : DGModule A) (n : GrassmannFiber N b) :
    EvenLinear (fun m : GrassmannFiber M a => externalPair M N m n) := evenLinear_pair_left n

@[fun_prop] lemma evenLinear_externalPair_right (N : DGModule B) (m : GrassmannFiber M a) :
    EvenLinear (fun n : GrassmannFiber N b => externalPair M N m n) := evenLinear_pair_right m

@[simp] lemma transform_externalPair (t : Symmetry) (m : GrassmannFiber M a)
    (n : GrassmannFiber N b) :
    transform t (externalPair M N m n) = externalPair M N (transform t m) (transform t n) :=
      transform_pair ..

@[simp] lemma act_externalPair (x : GrassmannHom A a a') (y : GrassmannHom B b b')
    (m : GrassmannFiber M a)
    (n : GrassmannFiber N b) :
    act (M.externalTensor N) (tensorHom x y) (externalPair M N m n) = externalPair M N (act M x m)
      (act N y n) :=
  bi_tensor_pair (M.act a a') (N.act b b') x y m n

lemma externalPair_determining (M : DGModule A) (N : DGModule B) {p : (A ⊗ B).Obj} :
    Determining (fun v : GrassmannFiber M p.1 × GrassmannFiber N p.2 => externalPair M N v.1 v.2) :=
  pair_determining

lemma externalPair_ext {p : (A ⊗ B).Obj} {X : Cochain}
    {f g : GrassmannFiber (M.externalTensor N) p → Grassmann X}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ (m : GrassmannFiber M p.1) (n : GrassmannFiber N p.2),
      f (externalPair M N m n) = g (externalPair M N m n)) (z) :
    f z = g z :=
  Grassmann.pair_ext hf hg h z

lemma send_boxMap {F : A ⟶ C} {G : B ⟶ D}
    (f : M ⟶ restrict F P) (g : N ⟶ restrict G Q)
    (m : GrassmannFiber M a) (n : GrassmannFiber N b) :
    send (externalMapOver f g) (a, b) (externalPair M N m n) =
      externalPair P Q (a := F.obj a) (b := G.obj b) (send f a m) (send g b n) :=
  map_tensorHom ((ev a).map f) ((ev b).map g) m n

end Grassmann

end

end OAI.CategoryTheory.DG
