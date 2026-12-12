import OAI.CategoryTheory.DG.DGModule.Extension

/-!
Balanced tensor products compose bimodules with natural unitors and associators satisfying the
triangle and pentagon identities.
-/

/-! Ordinary tensor product of dg bimodules. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann

variable {A B C : DG.DGCat}
  (P : DGModule (A ⊗ opp.obj B)) (Q : DGModule (B ⊗ C))

section
variable {a a' : A.Obj} {b b' : B.Obj} {c c' : C.Obj}

namespace DGModule
namespace compose

abbrev value (a c) := balancedTensor (P.row a) (Q.column c)

def right (a) (z : GrassmannHom C c c') : Grassmann (value P Q a c) → Grassmann (value P Q a c') :=
  balancedTensor.desc (P.row a) (Q.column c)
    (fun b p q => balancedPair (P.row a) (Q.column c') b p (act (Q.row b) z q))
    (by point_spine_rw) (by point_spine_rw)
    (by intro b b' y p q; point_spine_rw [balancedPair_balance, Grassmann.commute])

lemma right_balancedPair (z : GrassmannHom C c c') (a b p q) :
    compose.right P Q a z (balancedPair (P.row a) (Q.column c) b p q) =
      balancedPair (P.row a) (Q.column c') b p (act (Q.row b) z q) := by
  erw [compose.right, balancedTensor.desc_balancedPair]

@[fun_prop] lemma evenLinear_right (a) (z : GrassmannHom C c c') :
    EvenLinear (compose.right P Q a z) :=
  balancedTensor.evenLinear_desc ..

lemma evenLinear_right_z (a) (m : Grassmann (value P Q a c)) :
    EvenLinear (fun z : GrassmannHom C c c' => compose.right P Q a z m) :=
  balancedPair_external (compose.right P Q a) (evenLinear_right P Q a) (by
    intros; simp only [right_balancedPair]; point_spine_rw) m

def row (a) : Action C (value P Q a) where
  op := compose.right P Q a
  evenLinear_left := evenLinear_right_z P Q a
  evenLinear_right := evenLinear_right P Q a
  transform_op t z := balancedPair_transform_ext t (by point_spine_rw) (by point_spine_rw)
    (by point_spine_rw [right_balancedPair, transform_balancedPair, transform_act])
  op_ident _ := balancedPair_ext (by point_spine_rw) (by point_spine_rw)
    (by point_spine_rw [right_balancedPair, act_ident])
  op_mul z z' := balancedPair_ext (by point_spine_rw) (by point_spine_rw)
    (by point_spine_rw [right_balancedPair, act_mul])

lemma commute (x : GrassmannHom A a a') (z : GrassmannHom C c c') (m) :
    convolve.op P (Q.column c') x (compose.right P Q a z m) =
      compose.right P Q a' z (convolve.op P (Q.column c) x m) := by
  revert m
  exact balancedPair_ext (by point_spine_rw) (by point_spine_rw)
    (by point_spine_rw [convolve.op_balancedPair, right_balancedPair])

def commutingActions : CommutingActions A C (value P Q) where
  col c := convolve.action P (Q.column c)
  row := compose.row P Q
  commute := compose.commute P Q

end compose

/-- Ordinary composition. -/
abbrev compose : DGModule (A ⊗ C) :=
  (compose.commutingActions P Q).rep

end DGModule

namespace Grassmann
open DGModule

def composePair (a) (b : B.Obj) (c) (p : GrassmannFiber P (a, b)) (q : GrassmannFiber Q (b, c)) :
    GrassmannFiber (P.compose Q) (a, c) :=
  balancedPair (P.row a) (Q.column c) b p q

@[fun_prop] lemma evenLinear_composePair_left (a b c q) :
    EvenLinear (fun p => composePair P Q a b c p q) :=
  evenLinear_balancedPair_left (P.row a) (Q.column c) b q

@[fun_prop] lemma evenLinear_composePair_right (a b c p) :
    EvenLinear (composePair P Q a b c p) :=
  evenLinear_balancedPair_right (P.row a) (Q.column c) b p

lemma transform_composePair (t : Symmetry) (a b c p q) :
    transform t (composePair P Q a b c p q) = composePair P Q a b c (transform t p)
      (transform t q) :=
  transform_balancedPair (P.row a) (Q.column c) t b p q

lemma composePair_balance (y : GrassmannHom B b b') (a c p q) :
    composePair P Q a b c (act (P.row a) (op y) p) q =
    composePair P Q a b' c p (act (Q.column c) y q) :=
  balancedPair_balance (P.row a) (Q.column c) y p q

lemma column_composePair (x : GrassmannHom A a a') (b c p q) :
    act ((P.compose Q).column c) x (composePair P Q a b c p q) =
    composePair P Q a' b c (act (P.column b) x p) q :=
  ((compose.commutingActions P Q).act_rep_column c x _).trans
    (convolve.op_balancedPair P (Q.column c) x b p q)

lemma row_composePair (z : GrassmannHom C c c') (a b p q) :
    act ((P.compose Q).row a) z (composePair P Q a b c p q) =
    composePair P Q a b c' p (act (Q.row b) z q) :=
  ((compose.commutingActions P Q).act_rep_row a z _).trans
    (compose.right_balancedPair P Q z a b p q)

lemma act_composePair (x : GrassmannHom A a a') (z : GrassmannHom C c c') (b p q) :
    act (P.compose Q) (tensorHom x z) (composePair P Q a b c p q) =
    composePair P Q a' b c' (act (P.column b) x p) (act (Q.row b) z q) := by
  point_spine_rw [act_tensorHom, row_composePair, column_composePair]

lemma composePair_determining (a c) :
    Determining (fun t : Σ b : B.Obj, GrassmannFiber P (a, b) × GrassmannFiber Q (b, c) =>
      composePair P Q a t.1 c t.2.1 t.2.2) :=
  balancedPair_determining (P.row a) (Q.column c)

variable {P Q} {X : Cochain}

lemma composePair_ext {f g : GrassmannFiber (P.compose Q) (a, c) → Grassmann X}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ b p q, f (composePair P Q a b c p q) = g (composePair P Q a b c p q)) (m) :
    f m = g m :=
  composePair_determining P Q a c hf hg (fun t => h t.1 t.2.1 t.2.2) m

lemma composePair_transform_ext {f g : GrassmannFiber (P.compose Q) (a, c) → Grassmann X}
    (t : Symmetry) (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ b p q, transform t (f (composePair P Q a b c p q)) =
      g (composePair P Q a b c (transform t p) (transform t q))) (m) :
    transform t (f m) = g (transform t m) :=
  Determining.transform_ext (composePair_determining P Q a c) t hf hg
    (fun _ => by rw [transform_composePair, h]) m

lemma composePair_external {Y : Cochain} (f : Grassmann X → GrassmannFiber (P.compose Q) (a, c) →
      Grassmann Y)
    (hf : ∀ x, EvenLinear (f x))
    (h : ∀ b p q, EvenLinear (fun x => f x (composePair P Q a b c p q))) (m) :
    EvenLinear (fun x => f x m) :=
  Determining.external (composePair_determining P Q a c) f hf (fun _ => h ..) m

variable (P Q a c)
  (f : ∀ b : B.Obj, GrassmannFiber P (a, b) → GrassmannFiber Q (b, c) → Grassmann X)
  (l : ∀ b q, EvenLinear (fun p => f b p q))
  (r : ∀ b p, EvenLinear (f b p))
  (h : ∀ ⦃b b'⦄ (y : GrassmannHom B b b') p q,
    f b (act (P.row a) (op y) p) q = f b' p (act (Q.column c) y q))

def foldComposePair : GrassmannFiber (P.compose Q) (a, c) → Grassmann X :=
  balancedTensor.desc (P.row a) (Q.column c) f l r h

@[fun_prop] lemma evenLinear_foldComposePair : EvenLinear (foldComposePair P Q a c f l r h) :=
  balancedTensor.evenLinear_desc (P.row a) (Q.column c) f l r h

lemma foldComposePair_composePair (b p q) :
    foldComposePair P Q a c f l r h (composePair P Q a b c p q) = f b p q :=
  balancedTensor.desc_balancedPair (P.row a) (Q.column c) f l r h b p q

end Grassmann
end

namespace DGModule.compose

variable (R : DGModule (A ⊗ C))

structure Pairing where
  op (a) (b : B.Obj) (c) : GrassmannFiber P (a, b) → GrassmannFiber Q (b, c) → GrassmannFiber R (a, c)
  evenLinear_left (a b c q) : EvenLinear (fun p => op a b c p q)
  evenLinear_right (a b c p) : EvenLinear (op a b c p)
  transform_op (t : Symmetry) (a b c p q) :
    transform t (op a b c p q) = op a b c (transform t p) (transform t q)
  balance {b b'} (y : GrassmannHom B b b') (a c p q) :
    op a b c (act (P.row a) (Grassmann.op y) p) q =
    op a b' c p (act (Q.column c) y q)
  column {a a'} (x : GrassmannHom A a a') (b c p q) :
    op a' b c (act (P.column b) x p) q = act (R.column c) x (op a b c p q)
  row {c c'} (z : GrassmannHom C c c') (a b p q) :
    op a b c' p (act (Q.row b) z q) = act (R.row a) z (op a b c p q)

namespace Pairing
variable {P Q R} (f : compose.Pairing P Q R)

def fold (a c) : GrassmannFiber (P.compose Q) (a, c) → GrassmannFiber R (a, c) :=
  foldComposePair P Q a c (fun b => f.op a b c) (fun b => f.evenLinear_left a b c)
    (fun b => f.evenLinear_right a b c) (fun _ _ y => f.balance y a c)

@[fun_prop] lemma evenLinear_fold (a c) : EvenLinear (f.fold a c) :=
  evenLinear_foldComposePair ..

lemma fold_composePair (a b c p q) :
    f.fold a c (composePair P Q a b c p q) = f.op a b c p q := by
  rw [fold, foldComposePair_composePair]

lemma natural {i j} (x : GrassmannHom (A ⊗ C) i j) (m) :
    f.fold j.1 j.2 (act (P.compose Q) x m) = act R x (f.fold i.1 i.2 m) :=
  natural_commutingActions (M := P.compose Q) (N := R) (fun i => f.fold i.1 i.2) (by point_spine_rw)
    (fun _ _ => composePair_ext (by point_spine_rw) (by point_spine_rw) (by point_spine_rw [column_composePair, fold_composePair, Pairing.column]))
    (fun _ {_ _} _ => composePair_ext (by point_spine_rw) (by point_spine_rw) (by point_spine_rw [row_composePair, fold_composePair, Pairing.row])) x m

def hom : P.compose Q ⟶ R :=
  moduleHom _ _ (fun i => f.fold i.1 i.2) (fun _ => evenLinear_fold ..)
    (fun _ t => composePair_transform_ext t (by point_spine_rw) (by point_spine_rw)
        (by point_spine_rw [fold_composePair, Pairing.transform_op]))
    (natural f)

lemma send_hom (a b c p q) :
    send f.hom (a, c) (composePair P Q a b c p q) = f.op a b c p q := by
  unfold hom
  rw [send_moduleHom _ _ _ _ _ (natural f)]
  exact fold_composePair ..

end Pairing

variable {P Q R}

lemma ext {f g : P.compose Q ⟶ R}
    (h : ∀ a b c p q, send f (a, c) (composePair P Q a b c p q) =
      send g (a, c) (composePair P Q a b c p q)) :
    f = g :=
  send_ext fun ⟨a, c⟩ => composePair_ext (by point_spine_rw) (by point_spine_rw) (fun b => h a b c)

end DGModule.compose

/-! ## Functoriality -/

namespace KernelMapOver

variable {P Q} {A' B' C' : DG.DGCat}
  {F : A ⟶ A'} {G : B ⟶ B'} {H : C ⟶ C'}
  {P' : DGModule (A' ⊗ opp.obj B')} {Q' : DGModule (B' ⊗ C')}
  (u : KernelMapOver F (opp.map G) P P') (v : KernelMapOver G H Q Q')

private def balancedComponent (a c) :
    (P.compose Q).C (a, c) ⟶ (P'.compose Q').C (F.obj a, H.obj c) :=
  balancedTensor.over (u.row a) (v.column c)

private lemma map_balancedComponent (a b c p q) :
    Grassmann.map (balancedComponent u v a c) (composePair P Q a b c p q) =
    composePair P' Q' (F.obj a) (G.obj b) (H.obj c) (u.mapFiber a b p) (v.mapFiber b c q) :=
  balancedTensor.over_balancedPair (u.row a) (v.column c) b p q

/-- Horizontal composition of bimodule maps. -/
def compose : KernelMapOver F H (P.compose Q) (P'.compose Q') :=
  KernelMapOver.assemble F H _ _ (balancedComponent u v) fun _ _ => composePair_ext
    (by point_spine_rw) (by point_spine_rw)
    (by point_spine_rw [act_composePair, map_balancedComponent, mapFiber_column, mapFiber_row])

lemma mapFiber_compose (a b c p q) :
    (compose u v).mapFiber a c (composePair P Q a b c p q) =
    composePair P' Q' (F.obj a) (G.obj b) (H.obj c) (u.mapFiber a b p) (v.mapFiber b c q) :=
  map_balancedComponent u v a b c p q

end KernelMapOver

namespace DGModule.compose

variable {P Q} {P' P'' : DGModule (A ⊗ opp.obj B)} {Q' Q'' : DGModule (B ⊗ C)}
  (u : P ⟶ P') (v : Q ⟶ Q')

def map : P.compose Q ⟶ P'.compose Q' :=
  (KernelMapOver.compose (G := 𝟙 B) (.of u) (.of v)).toHom

lemma send_map (a b c p q) :
    send (compose.map u v) (a, c) (composePair P Q a b c p q) =
    composePair P' Q' a b c (send u (a, b) p) (send v (b, c) q) :=
  KernelMapOver.mapFiber_compose (G := 𝟙 B) (.of u) (.of v) a b c p q

lemma map_id : compose.map (𝟙 P) (𝟙 Q) = 𝟙 _ :=
  compose.ext (by point_spine_rw [send_map, send_id])

lemma map_comp (u' : P' ⟶ P'') (v' : Q' ⟶ Q'') :
    compose.map (u ≫ u') (v ≫ v') = compose.map u v ≫ compose.map u' v' :=
  compose.ext (by point_spine_rw [send_map, send_comp])

end DGModule.compose

end

end OAI.CategoryTheory.DG

/-! Coherence of ordinary composition. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann

variable {A B C D : DG.DGCat}

namespace DGModule.compose
open TotalKernel (diagonal act_diagonal_column act_diagonal_row)
local infixr:80 " ⋄ " => DGModule.compose

/-! ## Associator -/

variable (P : DGModule (A ⊗ opp.obj B))
  (Q : DGModule (B ⊗ opp.obj C)) (R : DGModule (C ⊗ D))

namespace Associator

def assocPair (a c d) (r : GrassmannFiber R (c, d)) :
    GrassmannFiber (P ⋄ Q) (a, c) → GrassmannFiber (P ⋄ Q ⋄ R) (a, d) :=
  foldComposePair P Q a c
    (fun b p q => composePair P (Q ⋄ R) a b d p (composePair Q R b c d q r))
    (by point_spine_rw) (by point_spine_rw)
    (by point_spine_rw [composePair_balance, column_composePair])

lemma assocPair_composePair (a b c d p q r) :
    assocPair P Q R a c d r (composePair P Q a b c p q) =
    composePair P (Q ⋄ R) a b d p (composePair Q R b c d q r) := by
  erw [assocPair, foldComposePair_composePair]

@[fun_prop] lemma evenLinear_assocPair (a c d r) :
    EvenLinear (assocPair P Q R a c d r) :=
  evenLinear_foldComposePair ..

def hom : compose.Pairing (P ⋄ Q) R (P ⋄ Q ⋄ R) where
  op a c d m r := assocPair P Q R a c d r m
  evenLinear_left := evenLinear_assocPair P Q R
  evenLinear_right a c d := composePair_external (assocPair P Q R a c d) (by point_spine_rw) (by
    intros; simp only [assocPair_composePair]; point_spine_rw)
  transform_op := by
    intro t a c d m r; revert m
    exact composePair_transform_ext t (by point_spine_rw) (by point_spine_rw)
      (by point_spine_rw [assocPair_composePair, transform_composePair])
  balance := by
    intro _ _ _ _ _ m r; revert m
    exact composePair_ext (by point_spine_rw) (by point_spine_rw)
      (by point_spine_rw [row_composePair, assocPair_composePair, composePair_balance])
  column := by
    intro _ _ _ _ _ m r; revert m
    exact composePair_ext (by point_spine_rw) (by point_spine_rw)
      (by point_spine_rw [column_composePair, assocPair_composePair])
  row := by
    intro _ _ _ _ _ m r; revert m
    exact composePair_ext (by point_spine_rw) (by point_spine_rw)
      (by point_spine_rw [row_composePair, assocPair_composePair])

lemma send_fwd (a b c d p q r) :
    send (hom P Q R).hom (a, d)
      (composePair (P ⋄ Q) R a c d (composePair P Q a b c p q) r) =
    composePair P (Q ⋄ R) a b d p (composePair Q R b c d q r) :=
  ((hom P Q R).send_hom ..).trans (assocPair_composePair P Q R a b c d p q r)

def invAssocPair (a b d) (p : GrassmannFiber P (a, b)) :
    GrassmannFiber (Q ⋄ R) (b, d) → GrassmannFiber ((P ⋄ Q) ⋄ R) (a, d) :=
  foldComposePair Q R b d
    (fun c q r => composePair (P ⋄ Q) R a c d (composePair P Q a b c p q) r)
    (by point_spine_rw) (by point_spine_rw)
    (by point_spine_rw [← composePair_balance, row_composePair])

lemma invAssocPair_composePair (a b c d p q r) :
    invAssocPair P Q R a b d p (composePair Q R b c d q r) =
    composePair (P ⋄ Q) R a c d (composePair P Q a b c p q) r := by
  erw [invAssocPair, foldComposePair_composePair]

@[fun_prop] lemma evenLinear_invAssocPair (a b d p) :
    EvenLinear (invAssocPair P Q R a b d p) :=
  evenLinear_foldComposePair ..

def inv : compose.Pairing P (Q ⋄ R) ((P ⋄ Q) ⋄ R) where
  op := invAssocPair P Q R
  evenLinear_left a b d := composePair_external (invAssocPair P Q R a b d) (by point_spine_rw) (by
    intro c q r
    erw [funext (fun p => invAssocPair_composePair P Q R a b c d p q r)]
    point_spine_rw)
  evenLinear_right := evenLinear_invAssocPair P Q R
  transform_op t _ _ _ _ := composePair_transform_ext t (by point_spine_rw) (by point_spine_rw)
    (by point_spine_rw [invAssocPair_composePair, transform_composePair])
  balance _ _ _ _ := composePair_ext (by point_spine_rw) (by point_spine_rw)
    (by point_spine_rw [column_composePair, invAssocPair_composePair, composePair_balance])
  column _ _ _ _ := composePair_ext (by point_spine_rw) (by point_spine_rw) (by point_spine_rw [column_composePair, invAssocPair_composePair])
  row _ _ _ _ := composePair_ext (by point_spine_rw) (by point_spine_rw) (by point_spine_rw [row_composePair, invAssocPair_composePair])

lemma send_bwd (a b c d p q r) :
    send (inv P Q R).hom (a, d)
      (composePair P (Q ⋄ R) a b d p (composePair Q R b c d q r)) =
    composePair (P ⋄ Q) R a c d (composePair P Q a b c p q) r :=
  ((inv P Q R).send_hom ..).trans (invAssocPair_composePair P Q R a b c d p q r)

end Associator

open Associator in
def associator : ((P ⋄ Q) ⋄ R) ≅ P ⋄ Q ⋄ R where
  hom := (hom P Q R).hom
  inv := (inv P Q R).hom
  hom_inv_id := compose.ext (by
    intro _ _ _ m r; revert m
    exact composePair_ext (by point_spine_rw) (by point_spine_rw) (by point_spine_rw [send_comp,send_id,send_fwd,send_bwd]))
  inv_hom_id := compose.ext fun _ _ _ _ => composePair_ext (by point_spine_rw) (by point_spine_rw)
    (by point_spine_rw [send_comp, send_id, send_bwd, send_fwd])

lemma send_associator (a b c d p q r) :
    send (associator P Q R).hom (a, d) (composePair (P ⋄ Q) R a c d (composePair P Q a b c p q) r) =
    composePair P (Q ⋄ R) a b d p (composePair Q R b c d q r) :=
  Associator.send_fwd ..

end DGModule.compose

namespace Grassmann

variable {M N : DGModule A} (f : M ⟶ N) (s : ∀ a, GrassmannFiber N a → GrassmannFiber M a)
  (soft : ∀ a, EvenLinear (s a))
  (left : ∀ a m, s a (send f a m) = m)
  (right : ∀ a n, send f a (s a n) = n)

include left right

private lemma transform_back (a t n) :
    transform t (s a n) = s a (transform t n) := by
  rw [← left a (transform t (s a n)), ← transform_send, right]

private lemma act_back {a b} (x : GrassmannHom A a b) (n) :
    s b (act N x n) = act M x (s a n) := by
  rw [← left b (act M x _), send_act, right]

private def back : N ⟶ M :=
  moduleHom N M s soft (transform_back f s left right) (act_back f s left right)

private lemma send_back (a n) :
    send (back f s soft left right) a n = s a n :=
  send_moduleHom _ _ s soft (transform_back f s left right) (act_back f s left right) a n

def ofInverse : M ≅ N where
  hom := f
  inv := back f s soft left right
  hom_inv_id := send_ext fun a m => by rw [send_comp,send_id,send_back,left]
  inv_hom_id := send_ext fun a n => by rw [send_comp,send_id,send_back,right]

end Grassmann

namespace DGModule.compose

open TotalKernel (diagonal act_diagonal_column act_diagonal_row)
local infixr:80 " ⋄ " => DGModule.compose

/-! ## Left unitor -/

section
variable (P : DGModule (A ⊗ B))

namespace LeftUnit

def pairing : compose.Pairing (diagonal A) P P where
  op _ _ b x p := act (P.column b) x p
  evenLinear_left := by point_spine_rw
  evenLinear_right := by point_spine_rw
  transform_op := by point_spine_rw [transform_act]
  balance := by point_spine_rw [act_diagonal_row,unop_op,act_mul]
  column := by point_spine_rw [act_diagonal_column,act_mul]
  row := by point_spine_rw [Grassmann.commute]

lemma send_pairing (a i b) (x : GrassmannHom A i a) (p) :
    send (pairing P).hom (a, b) (composePair (diagonal A) P a i b x p) =
    act (P.column b) x p :=
  (pairing P).send_hom ..

def lift (i : (A ⊗ B).Obj) (p : GrassmannFiber P i) :
    GrassmannFiber (diagonal A ⋄ P) i :=
  composePair (diagonal A) P i.1 i.1 i.2 (ident A i.1) p

lemma evenLinear_lift (i) : EvenLinear (lift P i) := by unfold lift; point_spine_rw

lemma lift_send (i m) :
    lift P i (send (pairing P).hom i m) = m := by
  obtain ⟨a, b⟩ := i
  unfold lift
  revert m; refine composePair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro i x p
  point_spine_rw [send_pairing, ← composePair_balance, act_diagonal_row, unop_op, ident_mul]

lemma send_lift (i p) :
    send (pairing P).hom i (lift P i p) = p := by
  obtain ⟨a, b⟩ := i
  unfold lift
  point_spine_rw [send_pairing, act_ident]

end LeftUnit

open LeftUnit

def leftUnitor : diagonal A ⋄ P ≅ P :=
  ofInverse (pairing P).hom (lift P) (evenLinear_lift P) (lift_send P) (send_lift P)

lemma send_leftUnitor (a i b) (x : GrassmannHom A i a) (p) :
    send (leftUnitor P).hom (a, b) (composePair (diagonal A) P a i b x p) =
    act (P.column b) x p :=
  send_pairing P a i b x p

end

/-! ## Right unitor -/

section
variable (P : DGModule (A ⊗ opp.obj B))

namespace RightUnit

def pairing : compose.Pairing P (diagonal B) P where
  op a _ _ p y := act (P.row a) (Grassmann.op y) p
  evenLinear_left := by point_spine_rw
  evenLinear_right := by point_spine_rw
  transform_op := by point_spine_rw [transform_act,Grassmann.transform_op]
  balance := by point_spine_rw [act_diagonal_column,op_mul,act_mul]
  column := by point_spine_rw [Grassmann.commute]
  row := by point_spine_rw [act_diagonal_row,op_mul,act_mul,op_unop]

lemma send_pairing (a b i p) (y : GrassmannHom B i b) :
    send (pairing P).hom (a, i) (composePair P (diagonal B) a b i p y) =
    act (P.row a) (op y) p :=
  (pairing P).send_hom ..

def lift (i : (A ⊗ opp.obj B).Obj) (p : GrassmannFiber P i) :
    GrassmannFiber (P ⋄ diagonal B) i :=
  composePair P (diagonal B) i.1 i.2 i.2 p (ident B i.2)

lemma evenLinear_lift (i) : EvenLinear (lift P i) := by unfold lift; point_spine_rw

lemma lift_send (i m) :
    lift P i (send (pairing P).hom i m) = m := by
  obtain ⟨a, b⟩ := i
  unfold lift
  revert m; refine composePair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro i p y
  point_spine_rw [send_pairing, composePair_balance, act_diagonal_column, mul_ident]

lemma send_lift (i p) :
    send (pairing P).hom i (lift P i p) = p := by
  obtain ⟨a, b⟩ := i
  unfold lift
  point_spine_rw [send_pairing, op_ident, act_ident]

end RightUnit

open RightUnit

def rightUnitor : P ⋄ diagonal B ≅ P :=
  ofInverse (pairing P).hom (lift P) (evenLinear_lift P) (lift_send P) (send_lift P)

lemma send_rightUnitor (a b i p) (y : GrassmannHom B i b) :
    send (rightUnitor P).hom (a, i) (composePair P (diagonal B) a b i p y) =
    act (P.row a) (op y) p :=
  send_pairing P a b i p y

end

/-! ## Coherence -/

lemma triangle (P : DGModule (A ⊗ opp.obj B)) (Q : DGModule (B ⊗ C)) :
    (associator P (diagonal B) Q).hom ≫ compose.map (𝟙 P) (leftUnitor Q).hom =
    compose.map (rightUnitor P).hom (𝟙 Q) :=
  compose.ext (by
    intro _ _ _ m q; revert m
    exact composePair_ext (by point_spine_rw) (by point_spine_rw)
      (by point_spine_rw [send_comp,send_associator,send_map,send_id,send_leftUnitor,
        send_rightUnitor, composePair_balance]))

lemma pentagon {E : DG.DGCat} (P : DGModule (A ⊗ opp.obj B)) (Q : DGModule (B ⊗ opp.obj C))
    (R : DGModule (C ⊗ opp.obj D)) (S : DGModule (D ⊗ E)) :
    compose.map (associator P Q R).hom (𝟙 S) ≫
      (associator P (Q ⋄ R) S).hom ≫ compose.map (𝟙 P) (associator Q R S).hom =
    (associator (P ⋄ Q) R S).hom ≫ (associator P Q (R ⋄ S)).hom := by
  refine compose.ext ?_
  intro _ _ _ m s; revert m
  refine composePair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro _ m r; revert m
  exact composePair_ext (by point_spine_rw) (by point_spine_rw)
    (by point_spine_rw [send_comp, send_map, send_id, send_associator])

lemma associator_naturality
    {P P' : DGModule (A ⊗ opp.obj B)} {Q Q' : DGModule (B ⊗ opp.obj C)}
    {R R' : DGModule (C ⊗ D)}
    (u : P ⟶ P') (v : Q ⟶ Q') (w : R ⟶ R') :
    compose.map (compose.map u v) w ≫ (associator P' Q' R').hom =
    (associator P Q R).hom ≫ compose.map u (compose.map v w) :=
  compose.ext (by
    intro _ _ _ m r; revert m
    exact composePair_ext (by point_spine_rw) (by point_spine_rw)
      (by point_spine_rw [send_comp,send_map,send_associator]))

lemma leftUnitor_naturality {P P' : DGModule (A ⊗ B)} (u : P ⟶ P') :
    compose.map (𝟙 _) u ≫ (leftUnitor P').hom = (leftUnitor P).hom ≫ u :=
  compose.ext (by point_spine_rw [send_comp, send_map, send_id, send_leftUnitor, send_act_column])

lemma rightUnitor_naturality {P P' : DGModule (A ⊗ opp.obj B)} (u : P ⟶ P') :
    compose.map u (𝟙 _) ≫ (rightUnitor P').hom = (rightUnitor P).hom ≫ u :=
  compose.ext (by point_spine_rw [send_comp, send_map, send_id, send_rightUnitor, send_act_row])

end DGModule.compose

end

end OAI.CategoryTheory.DG
