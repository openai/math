import OAI.CategoryTheory.DG.ExternalTensor
import OAI.CategoryTheory.DG.Grassmann.ModuleActions
import OAI.CategoryTheory.DG.MonoidalCorrespondence
import OAI.CategoryTheory.DG.MonoidalProduct
import OAI.CategoryTheory.DG.PointRewrite

/-!
Kernels over pairs of DG categories form a total category. The diagonal kernel defines a strong
symmetric monoidal functor.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex

open Grassmann _root_.OAI.CategoryTheory.DG.DGCat

abbrev TotalKernel := TotalRepOver (tensor DG.DGCat)

namespace TotalKernel

variable {A B : DG.DGCat} {X Y Z : TotalKernel}

abbrev kernel (X : TotalKernel) : DGModule (X.base.1 ⊗ X.base.2) := X.rep

abbrev value (X : TotalKernel) (a : X.base.1.Obj) (b : X.base.2.Obj) : BigradedDG.Cochain :=
  X.kernel.C (a, b)

abbrev envelopeFiber (X : TotalKernel) (a : X.base.1.Obj) (b : X.base.2.Obj) :=
  Grassmann (X.value a b)

section
variable {a a' : X.base.1.Obj} {b b' : X.base.2.Obj}

abbrev fiberHom (f : X ⟶ Y) (a b) :
    X.value a b ⟶ Y.value (f.base.1.obj a) (f.base.2.obj b) :=
  f.app (a, b)

def mapEnvelope (f : X ⟶ Y) (m : X.envelopeFiber a b) :
    Y.envelopeFiber (f.base.1.obj a) (f.base.2.obj b) :=
  Grassmann.map (fiberHom f a b) m

open TotalRepOver

lemma sends (f : X ⟶ Y) (a b) :
    Sends f (X.rep.fiber (a, b)) (Y.rep.fiber (f.base.1.obj a, f.base.2.obj b)) (fiberHom f a b) :=
  DGModule.mapsFiber_fiber _ _

lemma fiberHom_id (X : TotalKernel) (a b) : fiberHom (𝟙 X) a b = 𝟙 (X.value a b) :=
  eq_of_heq (DGModule.MapsFiber.arrow (sends_id (X.rep.fiber (a, b))))

lemma fiberHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a b) :
    fiberHom (f ≫ g) a b = fiberHom f a b ≫ fiberHom g (f.base.1.obj a) (f.base.2.obj b) :=
  eq_of_heq (DGModule.MapsFiber.arrow ((sends f a b).comp (sends g ..)))

lemma ext_fiberHom {f g : X ⟶ Y}
    (base : f.base = g.base) (comp : ∀ a b, HEq (fiberHom f a b) (fiberHom g a b)) : f = g :=
  hom_ext base (fun a => comp a.1 a.2)

end

def actPair (X : TotalKernel) {a a' b b'} (x : GrassmannHom X.base.1 a a')
    (y : GrassmannHom X.base.2 b b')
    (m : X.envelopeFiber a b) : X.envelopeFiber a' b' :=
  act X.kernel (tensorHom x y) m

lemma mapEnvelope_actPair (f : X ⟶ Y) {a a' b b'} (x : GrassmannHom X.base.1 a a')
    (y : GrassmannHom X.base.2 b b')
    (m : X.envelopeFiber a b) :
    mapEnvelope f (X.actPair x y m) = Y.actPair (via f.base.1 x) (via f.base.2 y)
      (mapEnvelope f m) :=
  (send_over_act f.hom (tensorHom x y) m).trans
    (congrArg (act Y.kernel · (mapEnvelope f m)) (via_tensorHom f.base.1 f.base.2 x y))

section
variable (p : X.base.1 ⟶ Y.base.1) (q : X.base.2 ⟶ Y.base.2)
    (h : ∀ a b, X.value a b ⟶ Y.value (p.obj a) (q.obj b))

def Linear : Prop :=
  ∀ {a a' b b'} (x : GrassmannHom X.base.1 a a') (y : GrassmannHom X.base.2 b b') (m),
    Grassmann.map (h a' b') (X.actPair x y m) = Y.actPair (via p x) (via q y)
      (Grassmann.map (h a b) m)

private abbrev target : DGModule (X.base.1 ⊗ X.base.2) :=
  DGModule.restrict (p ⊗ₘ q) Y.kernel

private lemma target_actPair {a a' b b'} (x : GrassmannHom X.base.1 a a')
    (y : GrassmannHom X.base.2 b b') (m) :
    act (target (X := X) (Y := Y) p q) (tensorHom x y) m = Y.actPair (via p x) (via q y) m :=
  (act_restrict _ _ _ _).trans (congrArg (act Y.kernel · m) (via_tensorHom p q x y))

def build (linear : Linear (X := X) (Y := Y) p q h) : X ⟶ Y where
  base := ⟨p, q⟩
  hom := assemble (M := X.kernel) (N := target p q)
    (fun a => h a.1 a.2)
    (natural_tensorHom (M := X.kernel) (N := target p q)
      (fun a => Grassmann.map (h a.1 a.2)) (fun _ => evenLinear_map _)
      (fun x y m => (linear x y m).trans (target_actPair p q x y _).symm))

end

def diagActions (A : DG.DGCat) : CommutingActions A (opp.obj A) (fun a b => A.homComplex b a) where

  col _ := {
    op := Grassmann.mul
    evenLinear_left := evenLinear_mul_left
    evenLinear_right := evenLinear_mul_right
    transform_op := transform_mul
    op_ident _ := ident_mul
    op_mul := Grassmann.mul_assoc
  }
  row _ := {
    op := fun y m => m ⋄ₛ unop y
    evenLinear_left m := (evenLinear_mul_right m).comp evenLinear_unop
    evenLinear_right y := evenLinear_mul_left (unop y)
    transform_op t y m := transform_mul t m (unop y)
    op_ident _ := mul_ident
    op_mul x y m :=
      (congrArg (m ⋄ₛ ·) (unop_mul x y)).trans (Grassmann.mul_assoc _ _ _).symm
  }
  commute x y m := (Grassmann.mul_assoc x m (unop y)).symm

def diagonal (A : DG.DGCat) : DGModule (A ⊗ opp.obj A) := (diagActions A).rep

section
variable {a a' : A.Obj} {b b' : (opp.obj A).Obj}

lemma act_diagonal (x : GrassmannHom A a a') (y : GrassmannHom (opp.obj A) b b')
    (m : GrassmannHom A b a) :
    act (diagonal A) (tensorHom x y) m = x ⋄ₛ m ⋄ₛ unop y :=
  (diagActions A).act_rep x y m

lemma act_diagonal_column (b : (opp.obj A).Obj) (x : GrassmannHom A a a') (m : GrassmannHom A b a) :
    act ((diagonal A).column b) x m = x ⋄ₛ m :=
  (diagActions A).act_rep_column b x m

lemma act_diagonal_row (a : A.Obj) (y : GrassmannHom (opp.obj A) b b') (m : GrassmannHom A b a) :
    act ((diagonal A).row a) y m = m ⋄ₛ unop y :=
  (diagActions A).act_rep_row a y m

end

private def diagObj (A : DG.DGCat) : TotalKernel := ⟨⟨A, opp.obj A⟩, diagonal A⟩

private lemma linear_diag_aux (F : A ⟶ B) {a a' : A.Obj} {b b' : (opp.obj A).Obj}
    (x : GrassmannHom A a a') (y : GrassmannHom (opp.obj A) b b') (m : GrassmannHom A b a) :
    via F (act (diagonal A) (tensorHom x y) m) =
      act (diagonal B) (tensorHom (via F x) (via (opp.map F) y)) (via F m) := by
  erw [act_diagonal, act_diagonal, via_mul, via_mul]
  rfl

private def diagMap (F : A ⟶ B) : diagObj A ⟶ diagObj B :=
  build F (opp.map F) (fun a b => viaHom F b a) (linear_diag_aux F)

def diag : DG.DGCat ⥤ TotalKernel where
  obj := diagObj
  map := diagMap
  map_id A := ext_fiberHom rfl (fun a b => heq_of_eq (fiberHom_id (diagObj A) a b).symm)
  map_comp F G := ext_fiberHom rfl (fun a b => heq_of_eq (fiberHom_comp (diagMap F) (diagMap G) a b).symm)

lemma actPair_diag {a a' : A.Obj} {b b' : (opp.obj A).Obj}
    (x : GrassmannHom A a a') (y : GrassmannHom (opp.obj A) b b')
    (m : GrassmannHom A b a) :
    (diag.obj A).actPair x y m = x ⋄ₛ m ⋄ₛ unop y :=
  act_diagonal x y m

end TotalKernel

end

end OAI.CategoryTheory.DG

/-! The diagonal embedding preserves the tensor product. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory

namespace GrassmannArrow
variable {A B C D : DG.DGCat}

@[simp] lemma map_tensorδ (w : GrassmannArrow A) (x : GrassmannArrow B) (y : GrassmannArrow C)
    (z : GrassmannArrow D) :
    GrassmannArrow.map (tensorδ A B C D) (tensor (tensor w y) (tensor x z)) =
      tensor (tensor w x) (tensor y z) := by
  simp [tensorδ]

end GrassmannArrow

namespace Grassmann
variable {A B C D : DG.DGCat} {a a' : A.Obj} {b b' : B.Obj} {c c' : C.Obj} {d d' : D.Obj}

lemma via_tensorδ (w : GrassmannHom A a a') (x : GrassmannHom B b b')
    (y : GrassmannHom C c c') (z : GrassmannHom D d d') :
    via (tensorδ A B C D) (tensorHom (tensorHom w y) (tensorHom x z)) =
      tensorHom (tensorHom w x) (tensorHom y z) :=
  GrassmannArrow.val_ext (GrassmannArrow.map_tensorδ ⟨_, _, w⟩ ⟨_, _, x⟩ ⟨_, _, y⟩ ⟨_, _, z⟩)

end Grassmann

namespace TotalKernel
open Grassmann _root_.OAI.CategoryTheory.DG.DGCat

variable {A B : DG.DGCat} {X Y Z W : TotalKernel}

section
variable {a a' : X.base.1.Obj} {b b' : X.base.2.Obj}

@[fun_prop] lemma evenLinear_actPair_fst (y : GrassmannHom X.base.2 b b')
    (m : X.envelopeFiber a b) :
    EvenLinear (fun x : GrassmannHom X.base.1 a a' => X.actPair x y m) :=
  (evenLinear_act_left (M := X.kernel) m).comp (evenLinear_tensorHom_left y)

@[fun_prop] lemma evenLinear_actPair_snd (x : GrassmannHom X.base.1 a a')
    (m : X.envelopeFiber a b) :
    EvenLinear (fun y : GrassmannHom X.base.2 b b' => X.actPair x y m) :=
  (evenLinear_act_left (M := X.kernel) m).comp (evenLinear_tensorHom_right x)

@[fun_prop] lemma evenLinear_actPair (x : GrassmannHom X.base.1 a a')
    (y : GrassmannHom X.base.2 b b') :
    EvenLinear (X.actPair x y) :=
  evenLinear_act_right X.kernel (tensorHom x y)

lemma actPair_ident (m : X.envelopeFiber a b) : X.actPair (ident _ a) (ident _ b) m = m := by
  unfold actPair
  rw [← ident_tensorHom, act_ident]

variable {c c' : Y.base.1.Obj} {d d' : Y.base.2.Obj}

def tensorFiber (m : X.envelopeFiber a b) (n : Y.envelopeFiber c d) :
    (X ⊗ Y).envelopeFiber (a, c) (b, d) :=
  pair m n

lemma tensorFiber_determining :
    Determining (fun p : X.envelopeFiber a b × Y.envelopeFiber c d => tensorFiber p.1 p.2) :=
  pair_determining

lemma actPair_tensorFiber (x : GrassmannHom X.base.1 a a') (y : GrassmannHom X.base.2 b b')
    (u : GrassmannHom Y.base.1 c c') (v : GrassmannHom Y.base.2 d d')
    (m : X.envelopeFiber a b) (n : Y.envelopeFiber c d) :
    (X ⊗ Y).actPair (tensorHom x u) (tensorHom y v) (tensorFiber m n) =
      tensorFiber (X.actPair x y m) (Y.actPair u v n) :=
  (act_restrict (tensorδ X.base.1 X.base.2 Y.base.1 Y.base.2)
    (X.kernel.externalTensor Y.kernel) (tensorHom (tensorHom x u) (tensorHom y v)) (tensorFiber m n)).trans
  ((congrArg (act (X.kernel.externalTensor Y.kernel) · (tensorFiber m n))
      (via_tensorδ x y u v)).trans
    (act_externalPair (M := X.kernel) (N := Y.kernel) (tensorHom x y) (tensorHom u v) m n))

end

lemma linear_unit {X Y : TotalKernel} {p : X.base.1 ⟶ Y.base.1} {q : X.base.2 ⟶ Y.base.2}
    (h : ∀ a b, X.value a b ⟶ Y.value (p.obj a) (q.obj b))
    (fst : ∀ {a a'} (_ : GrassmannHom X.base.1 a a'), a = a')
    (snd : ∀ {b b'} (_ : GrassmannHom X.base.2 b b'), b = b')
    (fst_s : ∀ a, Determining (fun _ : Unit => ident X.base.1 a))
    (snd_s : ∀ b, Determining (fun _ : Unit => ident X.base.2 b)) :
    Linear p q h := by
  intro a a' b b' x y m
  obtain rfl := fst x
  obtain rfl := snd y
  revert x
  refine fst_s a ((evenLinear_map (h a b)).comp (evenLinear_actPair_fst y m))
    ((evenLinear_actPair_fst (via q y) (Grassmann.map (h a b) m)).comp (evenLinear_via p)) fun _ => ?_
  rw [via_ident]
  revert y
  refine snd_s b ((evenLinear_map (h a b)).comp (evenLinear_actPair_snd (ident _ a) m))
    ((evenLinear_actPair_snd (ident _ _) (Grassmann.map (h a b) m)).comp (evenLinear_via q)) fun _ => ?_
  rw [via_ident, actPair_ident, actPair_ident]

open Functor.LaxMonoidal Functor.OplaxMonoidal

private def diagUnitHomOver : 𝟙_ TotalKernel ⟶ diag.obj (𝟙_ DG.DGCat) :=
  build (𝟙 (𝟙_ DG.DGCat)) (ε opp) (fun _ _ => 𝟙 _)
    (by
      apply linear_unit
      · intros; rfl
      · intros; rfl
      · intros; exact unitVec_determining
      · intros; exact unitVec_determining)

private def diagUnitInv : diag.obj (𝟙_ DG.DGCat) ⟶ 𝟙_ TotalKernel :=
  build (𝟙 (𝟙_ DG.DGCat)) (η opp) (fun _ _ => 𝟙 _)
    (by
      apply linear_unit
      · intros; rfl
      · intros; rfl
      · intros; exact unitVec_determining
      · intros; exact unitVec_determining)

def diagUnit : 𝟙_ TotalKernel ≅ diag.obj (𝟙_ DG.DGCat) where
  hom := diagUnitHomOver
  inv := diagUnitInv
  hom_inv_id := ext_fiberHom rfl <| fun _ _ => by rw [fiberHom_comp,fiberHom_id]; rfl
  inv_hom_id := ext_fiberHom rfl <| fun _ _ => by rw [fiberHom_comp,fiberHom_id]; rfl

section

private lemma diagTensor_action
    {a a' : A.Obj} {b b' : B.Obj} {c c' : (opp.obj A).Obj} {d d' : (opp.obj B).Obj}
    (x : GrassmannHom A a a') (y : GrassmannHom B b b') (u : GrassmannHom (opp.obj A) c c')
    (v : GrassmannHom (opp.obj B) d d')
    (m : (diag.obj A).envelopeFiber a c) (n : (diag.obj B).envelopeFiber b d) :
    (diag.obj A ⊗ diag.obj B).actPair (tensorHom x y) (tensorHom u v) (tensorFiber m n) =
      (diag.obj (A ⊗ B)).actPair (tensorHom x y) (via (μ opp A B) (tensorHom u v))
        (tensorFiber (X := diag.obj A) (Y := diag.obj B) m n) := by
  let m' : GrassmannHom A c a := m
  let n' : GrassmannHom B d b := n
  have l := actPair_tensorFiber (X := diag.obj A) (Y := diag.obj B) x u y v m n
  have l' := congrArg₂ (fun w z => tensorFiber (X := diag.obj A) (Y := diag.obj B) w z)
    (actPair_diag x u m') (actPair_diag y v n')
  have r := congrArg (fun w => (diag.obj (A ⊗ B)).actPair (tensorHom x y) w (tensorHom m' n'))
    (via_oppTensor u v)
  have r' := actPair_diag (tensorHom x y) (op (tensorHom (unop u) (unop v))) (tensorHom m' n')
  have h := congrArg (fun w => tensorHom x y ⋄ₛ w) (mul_tensorHom (unop u) (unop v) m' n')
  exact (l.trans l').trans
    (((r.trans r').trans h).trans (mul_tensorHom (m' ⋄ₛ unop u) (n' ⋄ₛ unop v) x y)).symm

end

lemma linear_determining {p : X.base.1 ⟶ Y.base.1} {q : X.base.2 ⟶ Y.base.2}
    (h : ∀ a b, X.value a b ⟶ Y.value (p.obj a) (q.obj b))
    {a a' b b'} {α β γ : Type*}
    {s : α → GrassmannHom X.base.1 a a'} {t : β → GrassmannHom X.base.2 b b'}
      {w : γ → X.envelopeFiber a b}
    (S : Determining s) (T : Determining t) (U : Determining w)
    (lin : ∀ i j k, Grassmann.map (h _ _) (X.actPair (s i) (t j) (w k)) =
      Y.actPair (via p (s i)) (via q (t j)) (Grassmann.map (h _ _) (w k)))
    (x : GrassmannHom X.base.1 a a') (u : GrassmannHom X.base.2 b b') (m) :
    Grassmann.map (h a' b') (X.actPair x u m) =
      Y.actPair (via p x) (via q u) (Grassmann.map (h a b) m) := by
  revert x
  refine S ((evenLinear_map (h a' b')).comp (evenLinear_actPair_fst u m))
    ((evenLinear_actPair_fst (via q u) (Grassmann.map (h a b) m)).comp (evenLinear_via p)) fun i => ?_
  revert u
  refine T ((evenLinear_map (h a' b')).comp (evenLinear_actPair_snd (s i) m))
    ((evenLinear_actPair_snd (via p (s i)) (Grassmann.map (h a b) m)).comp (evenLinear_via q)) fun j => ?_
  revert m
  exact U ((evenLinear_map (h a' b')).comp (evenLinear_actPair _ _))
    ((evenLinear_actPair _ _).comp (evenLinear_map (h a b))) (lin i j)

lemma linear_tensorFiber
    (p : (X ⊗ Y).base.1 ⟶ Z.base.1) (q : (X ⊗ Y).base.2 ⟶ Z.base.2)
    (h : ∀ a b, (X ⊗ Y).value a b ⟶ Z.value (p.obj a) (q.obj b))
    (lin : ∀ {a a' b b' c c' d d'} (x : GrassmannHom X.base.1 a a') (y : GrassmannHom Y.base.1 b b')
      (u : GrassmannHom X.base.2 c c') (v : GrassmannHom Y.base.2 d d')
      (m : X.envelopeFiber a c) (n : Y.envelopeFiber b d),
      Grassmann.map (h _ _) ((X ⊗ Y).actPair (tensorHom x y) (tensorHom u v) (tensorFiber m n)) =
        Z.actPair (via p (tensorHom x y)) (via q (tensorHom u v)) (Grassmann.map (h _ _) (tensorFiber m n))) :
    Linear p q h := by
  intro a a' b b'
  rcases a with ⟨a, b₁⟩; rcases b with ⟨c, d⟩
  rcases a' with ⟨a', b'₁⟩; rcases b' with ⟨c', d'⟩
  exact linear_determining (X := X ⊗ Y) (Y := Z) (p := p) (q := q) h
    (a := (a, b₁)) (a' := (a', b'₁)) (b := (c, d)) (b' := (c', d'))
    (α := GrassmannHom X.base.1 a a' × GrassmannHom Y.base.1 b₁ b'₁)
    (β := GrassmannHom X.base.2 c c' × GrassmannHom Y.base.2 d d')
    (γ := X.envelopeFiber a c × Y.envelopeFiber b₁ d)
    (s := fun x => tensorHom x.1 x.2)
    (t := fun x => tensorHom x.1 x.2)
    (w := fun x => tensorFiber x.1 x.2)
    (tensorHom_determining (A := X.base.1) (B := Y.base.1) (p := (a, b₁)) (q := (a', b'₁)))
    (tensorHom_determining (A := X.base.2) (B := Y.base.2) (p := (c, d)) (q := (c', d')))
    (tensorFiber_determining (X := X) (Y := Y) (a := a) (c := b₁) (b := c) (d := d))
    (fun xy uv mn => lin xy.1 xy.2 uv.1 uv.2 mn.1 mn.2)

set_option backward.isDefEq.respectTransparency false

private lemma diagTensorHom_linear (A B : DG.DGCat) :
    Linear (X := diag.obj A ⊗ diag.obj B) (Y := diag.obj (A ⊗ B))
      (𝟙 (A ⊗ B)) (μ opp A B) (fun _ _ => 𝟙 _) := by
  apply linear_tensorFiber
  intro a a' b b' c c' d d' x y u v m n
  rw [Grassmann.map_id, Grassmann.map_id]
  exact (diagTensor_action x y u v m n).trans
    (congrArg (fun w => (diag.obj (A ⊗ B)).actPair w _ _) (via_id (A := A ⊗ B) (tensorHom x y)).symm)

private def diagTensorHom (A B : DG.DGCat) : diag.obj A ⊗ diag.obj B ⟶ diag.obj (A ⊗ B) :=
  build (𝟙 (A ⊗ B)) (μ opp A B) (fun _ _ => 𝟙 _) (diagTensorHom_linear A B)

private def diagTensorInv (A B : DG.DGCat) : diag.obj (A ⊗ B) ⟶ diag.obj A ⊗ diag.obj B :=
  build (𝟙 (A ⊗ B)) (δ opp A B) (fun _ _ => 𝟙 _) (by
    intro a a' b b' x u m
    have e : via (μ opp A B) (via (δ opp A B) u) = u :=
      (via_comp (δ opp A B) (μ opp A B) u).symm.trans
        (via_id (A := opp.obj (A ⊗ B)) u)
    have f : via (𝟙 (A ⊗ B)) (via (𝟙 (A ⊗ B)) x) = x :=
      (via_id _).trans (via_id _)
    have r := diagTensorHom_linear A B (via (𝟙 (A ⊗ B)) x) (via (δ opp A B) u) m
    rw [Grassmann.map_id, Grassmann.map_id]
    rw [Grassmann.map_id, Grassmann.map_id] at r
    exact (congrArg₂ (fun w z => (diag.obj (A ⊗ B)).actPair w z m) f.symm e.symm).trans r.symm)

def diagTensor (A B : DG.DGCat) : diag.obj A ⊗ diag.obj B ≅ diag.obj (A ⊗ B) where
  hom := diagTensorHom A B
  inv := diagTensorInv A B
  hom_inv_id := ext_fiberHom rfl <| fun _ _ => by rw [fiberHom_comp,fiberHom_id]; rfl
  inv_hom_id := ext_fiberHom rfl <| fun _ _ => by rw [fiberHom_comp,fiberHom_id]; rfl

end TotalKernel

end

end OAI.CategoryTheory.DG

/-! The diagonal functor is strong symmetric monoidal. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory

section
open BigradedDG (Cochain)

namespace DGCat

structure HomEndpoints (A : DG.DGCat) (u : Cochain) where
  src : A.Obj
  tgt : A.Obj
  eq : A.homComplex src tgt = u

abbrev HomEndpoints.homFiber {A : DG.DGCat} {u : Cochain} (x : HomEndpoints A u) : HomFiber A :=
  ⟨x.src, x.tgt, u, x.eq⟩

abbrev HomFiber.endpoints {A : DG.DGCat} (x : HomFiber A) : HomEndpoints A x.complex :=
  ⟨x.src, x.tgt, x.eq⟩

def homFibers : MonoidalCorrespondence DG.DGCat Cochain where
  ObjectWitness := HomEndpoints
  compatible f a b := MapsHomFiber f a.homFiber b.homFiber
  unit := oneHomFiber.endpoints
  tensor a b := (a.homFiber.pair b.homFiber).endpoints
  comp := MapsHomFiber.comp
  left a _ _ r := r.whisker_left a.homFiber
  right c _ _ r := r.whisker_right c.homFiber
  assoc a b c := mapsHomFiber_assoc a.homFiber b.homFiber c.homFiber
  lu a := mapsHomFiber_left a.homFiber
  ru a := mapsHomFiber_right a.homFiber
  braid a b := mapsHomFiber_braid a.homFiber b.homFiber

end DGCat

namespace TotalRepOver

variable {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    {Q : D ⥤ DG.DGCat} [Q.Braided]

structure FiberIndex (X : TotalRepOver Q) (u : Cochain) where
  i : (Q.obj X.base).Obj
  eq : u = X.rep.C i

abbrev FiberIndex.fiberPoint {X : TotalRepOver Q} {u} (x : X.FiberIndex u) : X.FiberPoint :=
  ⟨x.i, u, x.eq⟩

abbrev fiberIndex {X : TotalRepOver Q} (x : X.FiberPoint) : X.FiberIndex x.complex := ⟨x.obj, x.eq⟩

variable (Q)

def fiberPointScan : MonoidalCorrespondence (TotalRepOver Q) Cochain where
  ObjectWitness := FiberIndex
  compatible f a b := Sends f a.fiberPoint b.fiberPoint
  unit := fiberIndex (unitPoint Q)
  tensor a b := fiberIndex (pair a.fiberPoint b.fiberPoint)
  comp := Sends.comp
  left a _ _ r := r.left a.fiberPoint
  right c _ _ r := r.right c.fiberPoint
  assoc a b c := sends_reassoc a.fiberPoint b.fiberPoint c.fiberPoint
  lu a := sends_leftUnitHom a.fiberPoint
  ru a := sends_rightUnitHom a.fiberPoint
  braid a b := sends_swap a.fiberPoint b.fiberPoint

def baseScan : MonoidalCorrespondence (TotalRepOver Q) D where
  ObjectWitness X := MonoidalCorrespondence.Same X.base
  compatible f _ _ g := HEq f.base g
  unit := .here
  tensor a b := by cases a; cases b; exact .here
  comp := by
    intro _ _ _ _ _ _ a b c f g φ ψ r s
    cases a; cases b; cases c; cases r; cases s; rfl
  left := by
    intro _ _ _ _ _ _ b c a g ψ r
    cases a; cases b; cases c; cases r; rfl
  right := by
    intro _ _ _ _ _ _ a b c f φ r
    cases a; cases b; cases c; cases r; rfl
  assoc a b c := by cases a; cases b; cases c; rfl
  lu a := by cases a; rfl
  ru a := by cases a; rfl
  braid a b := by cases a; cases b; rfl

variable {Q}

theorem scan_ext {X Y : TotalRepOver Q} {f g : X ⟶ Y}
    (b : (baseScan Q).compare f g)
    (d : (fiberPointScan Q).compare f g) : f = g := by
  obtain ⟨_, _, _, r, s⟩ := b MonoidalCorrespondence.Same.here
  apply fiberPoint_ext (eq_of_heq (HEq.trans r (HEq.symm s)))
  intro x
  obtain ⟨u, y, φ, t, h⟩ := d (fiberIndex x)
  change Y.FiberIndex u at y
  change Sends f x y.fiberPoint φ at t
  exact agree t h rfl

end TotalRepOver
end
namespace TotalKernel
open TotalRepOver _root_.OAI.CategoryTheory.DG.DGCat Functor.LaxMonoidal

variable {A B C : DG.DGCat}

abbrev diagFiber (x : HomFiber A) : (diag.obj A).FiberPoint :=
  ⟨(x.tgt, x.src), x.complex, x.eq.symm⟩

lemma diagFiber_surj (z : (diag.obj A).FiberPoint) : ∃ x, z = diagFiber x := by
  rcases z with ⟨a, c, e⟩
  subst c
  exact ⟨homFiber A a.2 a.1, rfl⟩

lemma sends_diag {f : A ⟶ B} {x y φ} (s : MapsHomFiber f x y φ) :
    Sends (diag.map f) (diagFiber x) (diagFiber y) φ := by
  induction s using MapsHomFiber.ind with | _ a b =>
  exact sends (diag.map f) b a

lemma sends_unit :
    Sends diagUnit.hom (unitPoint (tensor DG.DGCat)) (diagFiber oneHomFiber) (𝟙 _) :=
  sends diagUnit.hom () ()

lemma sends_tensor (x : HomFiber A) (y : HomFiber B) :
    Sends (diagTensor A B).hom (pair (diagFiber x) (diagFiber y))
      (diagFiber (x.pair y)) (𝟙 (x.complex ⊗ y.complex)) := by
  induction x using HomFiber.ind with | _ a b =>
  induction y using HomFiber.ind with | _ c d =>
  exact sends (diagTensor A B).hom (b, d) (a, c)

private noncomputable def diagMonoidalData : MonoidalCorrespondence.Patch diag :=
  ⟨diagUnit, diagTensor⟩

private noncomputable def testBase : MonoidalCorrespondence.Compatible
    (MonoidalCorrespondence.ident DG.DGCat) (baseScan (tensor DG.DGCat))
      ((𝟭 DG.DGCat).prod' opp) diagMonoidalData where
  cast a := by cases a; exact MonoidalCorrespondence.Same.here
  map := by
    intro _ _ _ _ a b f φ s
    cases a; cases b; cases s; exact HEq.rfl
  one := by
    apply heq_of_eq
    apply Prod.hom_ext <;> simp <;> rfl
  pair a b := by
    cases a; cases b; apply heq_of_eq
    apply Prod.hom_ext <;> simp <;> rfl
  transport f a := by
    cases a; exact ⟨_, MonoidalCorrespondence.Same.here, f, HEq.rfl⟩
  ind _ h _ a := by cases a; exact h MonoidalCorrespondence.Same.here
  unit _ h _ a := by cases a; exact h
  tensor _ h _ a := by cases a; exact h MonoidalCorrespondence.Same.here MonoidalCorrespondence.Same.here

open BigradedDG (Cochain)

private noncomputable def testFiber : MonoidalCorrespondence.Compatible
    homFibers (fiberPointScan (_root_.CategoryTheory.MonoidalCategory.tensor DG.DGCat))
      (𝟭 Cochain) diagMonoidalData where
  cast {A u} a := fiberIndex (diagFiber (HomEndpoints.homFiber a))

  map := by
    intro A B u v a b f φ r
    exact sends_diag (x := HomEndpoints.homFiber a) (y := HomEndpoints.homFiber b) r
  one := sends_unit
  pair a b := sends_tensor (HomEndpoints.homFiber a) (HomEndpoints.homFiber b)
  transport f a := by
    obtain ⟨x, φ, s⟩ := read_exists f (HomEndpoints.homFiber a)
    exact ⟨_, x.endpoints, φ, s⟩
  ind := by
    intro A p h u a
    change p (fiberIndex (FiberIndex.fiberPoint a))
    generalize FiberIndex.fiberPoint a = d
    obtain ⟨x, rfl⟩ := diagFiber_surj d
    exact h x.endpoints
  unit := by
    intro p h u a
    change p (fiberIndex (FiberIndex.fiberPoint a))
    generalize FiberIndex.fiberPoint a = d
    rw [eq_unitPoint d]
    exact h
  tensor := by
    intro _ _ p h u a
    change p (fiberIndex (FiberIndex.fiberPoint a))
    generalize FiberIndex.fiberPoint a = d
    obtain ⟨x, y, rfl⟩ := pair_surj d
    exact h (fiberIndex x) (fiberIndex y)

private theorem diagMonoidal_coherent :
    MonoidalCorrespondence.Coherent diagMonoidalData (fun f g => f = g) :=
  MonoidalCorrespondence.combine testBase.coherent testFiber.coherent scan_ext

instance : diag.Monoidal := diagMonoidalData.monoidal diagMonoidal_coherent

instance : diag.Braided := diagMonoidalData.braided diagMonoidal_coherent

end TotalKernel

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann
open DGModule

variable {A B A' B' A'' B'' : DG.DGCat}

structure KernelMapOver (F : A ⟶ A') (G : B ⟶ B') (M : DGModule (A ⊗ B))
    (M' : DGModule (A' ⊗ B')) where
  hom : M ⟶ restrict (F ⊗ₘ G) M'

namespace KernelMapOver

variable {F : A ⟶ A'} {G : B ⟶ B'} {M : DGModule (A ⊗ B)} {M' : DGModule (A' ⊗ B')}
  (f : KernelMapOver F G M M')
  {a a' : A.Obj} {b b' : B.Obj}

def app (a b) : M.C (a, b) ⟶ M'.C (F.obj a, G.obj b) := f.hom.app (a, b)

def mapFiber (a b) : GrassmannFiber M (a, b) → GrassmannFiber M' (F.obj a, G.obj b) :=
  Grassmann.map (f.app a b)

lemma send_hom (m : GrassmannFiber M (a, b)) :
    send f.hom (a, b) m = f.mapFiber a b m := rfl

lemma map_app (a b m) : Grassmann.map (f.app a b) m = f.mapFiber a b m := rfl

@[fun_prop] lemma evenLinear_mapFiber (a b) : EvenLinear (f.mapFiber a b) := evenLinear_map _

/-! ## Action -/

lemma mapFiber_act (x : GrassmannHom A a a') (y : GrassmannHom B b b') (m) :
    f.mapFiber a' b' (act M (tensorHom x y) m) =
    act M' (tensorHom (via F x) (via G y)) (f.mapFiber a b m) := by
  point_spine_rw [← send_hom, send_over_act, via_tensorHom]

lemma mapFiber_column (x : GrassmannHom A a a') (b m) :
    f.mapFiber a' b (act (M.column b) x m) =
    act (M'.column (G.obj b)) (via F x) (f.mapFiber a b m) := by
  point_spine_rw [act_column, mapFiber_act, via_ident]

lemma mapFiber_row (a) (y : GrassmannHom B b b') (m) :
    f.mapFiber a b' (act (M.row a) y m) =
    act (M'.row (F.obj a)) (via G y) (f.mapFiber a b m) := by
  point_spine_rw [act_row, mapFiber_act, via_ident]

def column (b) : M.column b ⟶ restrict F (M'.column (G.obj b)) :=
  Grassmann.assemble (fun a => f.app a b)
    (by point_spine_rw [map_app, mapFiber_column, act_restrict])

def row (a) : M.row a ⟶ restrict G (M'.row (F.obj a)) :=
  Grassmann.assemble (fun b => f.app a b)
    (by point_spine_rw [map_app, mapFiber_row, act_restrict])

section
variable (F G M M')

def assemble (s : ∀ a b, M.C (a, b) ⟶ M'.C (F.obj a, G.obj b))
    (h : ∀ {a a' b b'} (x : GrassmannHom A a a') (y : GrassmannHom B b b') (m),
      Grassmann.map (s a' b') (act M (tensorHom x y) m) =
      act M' (tensorHom (via F x) (via G y)) (Grassmann.map (s a b) m)) :
    KernelMapOver F G M M' :=
  let X : TotalKernel := ⟨⟨A, B⟩, M⟩
  let Y : TotalKernel := ⟨⟨A', B'⟩, M'⟩
  let u : X ⟶ Y := TotalKernel.build F G s h
  ⟨u.hom⟩

end

/-! ## Maps over identities -/

section
variable {N : DGModule (A ⊗ B)}

def of (u : M ⟶ N) : KernelMapOver (𝟙 A) (𝟙 B) M N :=
  KernelMapOver.assemble _ _ _ _ (fun a b => (ev _).map u)
    (by point_spine_rw [map_send, send_act, via_id])

def toHom (u : KernelMapOver (𝟙 A) (𝟙 B) M N) : M ⟶ N :=
  Grassmann.assemble (fun p => u.app p.1 p.2)
    (natural_tensorHom (fun p => u.mapFiber p.1 p.2) (fun _ => evenLinear_mapFiber ..)
      (fun x y m => (mapFiber_act u x y m).trans (by rw [via_id, via_id]; rfl)))

lemma mapFiber_of (u : M ⟶ N) (a b m) :
    (of u).mapFiber a b m = send u (a, b) m := rfl

end

/-! ## Vertical composition -/

variable {F' : A' ⟶ A''} {G' : B' ⟶ B''} {M'' : DGModule (A'' ⊗ B'')}

def trans (f' : KernelMapOver F' G' M' M'') : KernelMapOver (F ≫ F') (G ≫ G') M M'' :=
  KernelMapOver.assemble _ _ _ _ (fun a b => f.app a b ≫ f'.app (F.obj a) (G.obj b))
    (by point_spine_rw [map_comp, map_app, mapFiber_act, via_comp])

lemma mapFiber_trans (f' : KernelMapOver F' G' M' M'') (a b m) :
    (f.trans f').mapFiber a b m =
    f'.mapFiber (F.obj a) (G.obj b) (f.mapFiber a b m) :=
  map_comp (f.app a b) (f'.app ..) m

end KernelMapOver

/-! ## Fixed bases -/

namespace Grassmann

variable {M N : DGModule (A ⊗ B)} {a a' : A.Obj} {b b' : B.Obj} (f : M ⟶ N)

lemma send_act_column (x : GrassmannHom A a a') (b m) :
    send f (a', b) (act (M.column b) x m) =
    act (N.column b) x (send f (a, b) m) := by
  point_spine_rw [act_column, send_act]

lemma send_act_row (a) (y : GrassmannHom B b b') (m) :
    send f (a, b') (act (M.row a) y m) =
    act (N.row a) y (send f (a, b) m) := by
  point_spine_rw [act_row, send_act]

end Grassmann

end

end OAI.CategoryTheory.DG
