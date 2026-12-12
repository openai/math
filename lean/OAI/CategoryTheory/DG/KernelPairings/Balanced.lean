import OAI.CategoryTheory.DG.KernelPairings.Families

/-!
A pairing compatible with the kernel actions factors through the coend and satisfies associativity
and unit identities.
-/

namespace OAI.CategoryTheory.DG.KernelPairings

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Grassmann

open _root_.OAI.CategoryTheory.DG.DGCat

namespace FiberPairing

variable {A B C X Y U : Cochain}
  {s : FiberPairing A B X} {t : FiberPairing X C U}
  {p : FiberPairing B C Y} {q : FiberPairing A Y U}

def Square (s : FiberPairing A B X) (t : FiberPairing X C U)
    (p : FiberPairing B C Y) (q : FiberPairing A Y U) : Prop :=
  ∀ x y z, t.op (s.op x y) z = q.op x (p.op y z)

lemma assocOver_id : s.AssocOver t p q (𝟙 U) ↔ s.Square t p q := by
  simp [AssocOver, Square]

lemma Square.box {A' B' C' X' Y' U' : Cochain}
    {s' : FiberPairing A' B' X'} {t' : FiberPairing X' C' U'}
    {p' : FiberPairing B' C' Y'} {q' : FiberPairing A' Y' U'}
    (h : s.Square t p q) (h' : s'.Square t' p' q') :
    (s.box s').Square (t.box t') (p.box p') (q.box q') := by
  simpa only [id_tensorHom_id, assocOver_id] using (assocOver_id.mpr h).box (assocOver_id.mpr h')

end FiberPairing

variable {A B C D : DG.DGCat}

/-- Compatible pairings. -/
structure BalancedPairing (P : Kernel A B) (Q : Kernel B C) (R : Kernel A C) where
  fiberPairing (a b c) : FiberPairing (cell P a b) (cell Q b c) (cell R a c)
  column (a u b c) :
    FiberPairing.Square (left P a u b) (fiberPairing a b c) (fiberPairing u b c) (left R a u c)
  balance (a b v c) :
    FiberPairing.Square (right P a b v) (fiberPairing a v c) (left Q b v c) (fiberPairing a b c)
  row (a b c d) :
    FiberPairing.Square (fiberPairing a b c) (right R a c d) (right Q b c d) (fiberPairing a b d)

local infixr:80 " ⋄ " => Kernel.compose

namespace BalancedPairing

variable {P : Kernel A B} {Q : Kernel B C} {R : Kernel A C}

def pair (s : KernelPairings.BalancedPairing P Q R) : DGModule.compose.Pairing P Q R where
  op a b c := (s.fiberPairing a b c).op
  evenLinear_left a b c := (s.fiberPairing a b c).left
  evenLinear_right a b c := (s.fiberPairing a b c).right
  transform_op t a b c := (s.fiberPairing a b c).equivariant t
  column x b c p q := s.column _ _ b c x p q
  balance y a c p q := s.balance a _ _ c p y q
  row z a b p q := (s.row a b _ _ p q (unop z)).symm

def fold (s : KernelPairings.BalancedPairing P Q R) : P ⋄ Q ⟶ R := s.pair.hom

lemma send_fold (s : KernelPairings.BalancedPairing P Q R) (a b c p q) :
    send s.fold (a, c) (composePair P Q a b c p q) = (s.fiberPairing a b c).op p q :=
  s.pair.send_hom ..

def universal (P : Kernel A B) (Q : Kernel B C) : KernelPairings.BalancedPairing P Q (P ⋄ Q) where
  fiberPairing a b c := {
    op := composePair P Q a b c
    left := evenLinear_composePair_left P Q a b c
    right := evenLinear_composePair_right P Q a b c
    equivariant t := transform_composePair P Q t a b c
  }
  column _ _ b c x p q := (column_composePair P Q x b c p q).symm
  balance a _ _ c p y q := composePair_balance P Q y a c p q
  row a b _ _ p q z := row_composePair P Q (op z) a b p q

lemma square_left (P : Kernel A B) (a u v b) :
    FiberPairing.Square (KernelPairings.mul A a u v) (left P a v b) (left P u v b) (left P a u b) :=
  fun x y p => act_mul (M := P.column b) x y p

lemma square_middle (P : Kernel A B) (a u v b) :
    FiberPairing.Square (left P a u v) (right P a v b) (right P u v b) (left P a u b) :=
  fun x p y => (Grassmann.commute P x (op y) p).symm

lemma square_right (P : Kernel A B) (a u v b) :
    FiberPairing.Square (right P a u v) (right P a v b) (KernelPairings.mul B u v b)
      (right P a u b) := by
  intro p x y
  simp only [right, KernelPairings.mul]
  rw [op_mul, act_mul]

def unitL (P : Kernel A B) : KernelPairings.BalancedPairing (Kernel.diagonal A) P P where
  fiberPairing := left P
  column _ _ _ _ := by rw [left_diag]; exact square_left _ _ _ _ _
  balance _ _ _ _ := by rw [right_diag]; exact square_left _ _ _ _ _
  row := square_middle P

def unitR (P : Kernel A B) : KernelPairings.BalancedPairing P (Kernel.diagonal B) P where
  fiberPairing := right P
  column := square_middle P
  balance _ _ _ _ := by rw [left_diag]; exact square_right _ _ _ _ _
  row _ _ _ _ := by rw [right_diag]; exact square_right _ _ _ _ _

lemma square_mul (a b c d : A.Obj) :
    FiberPairing.Square (KernelPairings.mul A a b c) (KernelPairings.mul A a c d)
      (KernelPairings.mul A b c d) (KernelPairings.mul A a b d) :=
  Grassmann.mul_assoc

def diagonal (A : DG.DGCat) :
    KernelPairings.BalancedPairing (Kernel.diagonal A) (Kernel.diagonal A) (Kernel.diagonal A) where
  fiberPairing := KernelPairings.mul A
  column _ _ _ _ := by rw [left_diag, left_diag]; exact square_mul _ _ _ _
  balance _ _ _ _ := by rw [right_diag, left_diag]; exact square_mul _ _ _ _
  row _ _ _ _ := by rw [right_diag, right_diag]; exact square_mul _ _ _ _

/-! ## Change bases -/

variable {A' B' C' : DG.DGCat} {P' : Kernel A' B'} {Q' : Kernel B' C'} {R' : Kernel A' C'}

def tensor (s : KernelPairings.BalancedPairing P Q R)
    (s' : KernelPairings.BalancedPairing P' Q' R') :
    KernelPairings.BalancedPairing (KernelPairings.tensor P P') (KernelPairings.tensor Q Q')
      (KernelPairings.tensor R R') where
  fiberPairing a b c := (s.fiberPairing a.1 b.1 c.1).box (s'.fiberPairing a.2 b.2 c.2)
  column := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, c'⟩ ⟨d, d'⟩
    rw [left_tensor, left_tensor]
    exact (s.column a b c d).box (s'.column a' b' c' d')
  balance := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, c'⟩ ⟨d, d'⟩
    rw [right_tensor, left_tensor]
    exact (s.balance a b c d).box (s'.balance a' b' c' d')
  row := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, c'⟩ ⟨d, d'⟩
    rw [right_tensor, right_tensor]
    exact (s.row a b c d).box (s'.row a' b' c' d')

def res (s : KernelPairings.BalancedPairing P' Q' R') (F : A ⟶ A') (G : B ⟶ B') (H : C ⟶ C') :
    KernelPairings.BalancedPairing (restrict F G P') (restrict G H Q') (restrict F H R') where
  fiberPairing a b c := s.fiberPairing (F.obj a) (G.obj b) (H.obj c)
  column a u b c x p q := by
    rw [left_restrict, left_restrict]
    exact s.column _ _ _ _ _ p q
  balance a b v c p y q := by
    rw [right_restrict, left_restrict]
    exact s.balance _ _ _ _ p _ q
  row a b c d p q z := by
    rw [right_restrict, right_restrict]
    exact s.row _ _ _ _ p q _

/-! ## Map on universal objects -/

variable {F : A ⟶ A'} {G : B ⟶ B'} {H : C ⟶ C'}

def Intertwines (s : KernelPairings.BalancedPairing P Q R)
    (t : KernelPairings.BalancedPairing P' Q' R')
    (u : Over F G P P') (v : Over G H Q Q') (w : Over F H R R') : Prop :=
  ∀ a b c, FiberPairing.Intertwines (s.fiberPairing a b c) (t.fiberPairing _ _ _)
    (overComponent u a b) (overComponent v b c) (overComponent w a c)

def combine (t : KernelPairings.BalancedPairing P' Q' R') (u : Over F G P P') (v : Over G H Q Q') :
    Over F H (P ⋄ Q) R' :=
  (KernelMapOver.compose (G := G) u v).trans (.of t.fold)

lemma intertwines_combine (t : KernelPairings.BalancedPairing P' Q' R') (u : Over F G P P')
    (v : Over G H Q Q') :
    (universal P Q).Intertwines t u v (t.combine u v) := by
  intro a b c p q
  change ((KernelMapOver.compose (G := G) u v).trans (.of t.fold)).mapFiber a c
      (composePair P Q a b c p q) = _
  point_spine_rw [KernelMapOver.mapFiber_trans, KernelMapOver.mapFiber_compose, KernelMapOver.mapFiber_of, send_fold]

lemma intertwines_compose (u : Over F G P P') (v : Over G H Q Q') :
    (universal P Q).Intertwines (universal P' Q') u v (KernelMapOver.compose (G := G) u v) :=
  fun a b c => KernelMapOver.mapFiber_compose (G := G) u v a b c

inductive Holds (s : KernelPairings.BalancedPairing P Q R) :
    ∀ (x : (total P).base.Obj) (y : (total Q).base.Obj)
    (z : (total R).base.Obj), FiberPairing ((total P).rep.C x) ((total Q).rep.C y)
      ((total R).rep.C z) → Prop
  | entry (a b c) : Holds s (a,b) (b,c) (a,c) (s.fiberPairing a b c)

def pairingFamily (s : KernelPairings.BalancedPairing P Q R) :
    PairingFamily (total P) (total Q) (total R) where
  holds := s.Holds
  unique := by
    intro x y z i j a b
    cases a; cases b; rfl

lemma entry (s : KernelPairings.BalancedPairing P Q R) (a b c) :
    s.pairingFamily.holds (a, b) (b, c) (a, c) (s.fiberPairing a b c) :=
  Holds.entry a b c

lemma intertwines {s : KernelPairings.BalancedPairing P Q R} {X Y Z : TotalRep}
    {t : PairingFamily X Y Z}
    {f : total P ⟶ X} {g : total Q ⟶ Y} {h : total R ⟶ Z}
    (e : ∀ a b c, ∃ d, t.holds (mapObj f (a, b)) (mapObj g (b, c)) (mapObj h (a, c)) d ∧
      (s.fiberPairing a b c).Intertwines d (fiber f (a, b)) (fiber g (b, c)) (fiber h (a, c))) :
    s.pairingFamily.Intertwines t f g h := by
  intro x y z i w
  obtain ⟨a, b, c⟩ := w
  exact e a b c

def JointlyEpic (s : KernelPairings.BalancedPairing P Q R) : Prop :=
  ∀ a c {X : Cochain} (f g : Grassmann (cell R a c) → Grassmann X),
    EvenLinear f → EvenLinear g →
    (∀ b p q, f ((s.fiberPairing a b c).op p q) = g ((s.fiberPairing a b c).op p q)) →
      ∀ x, f x = g x

lemma jointlyEpic (P : Kernel A B) (Q : Kernel B C) : (universal P Q).JointlyEpic :=
  fun a c _ _ _ => composePair_ext (P := P) (Q := Q) (a := a) (c := c)

lemma JointlyEpic.pairingFamily {s : KernelPairings.BalancedPairing P Q R} (gen : s.JointlyEpic) :
    s.pairingFamily.Presents := by
  rintro ⟨a, c⟩ X f g h
  exact faithful (gen a c _ _ (evenLinear_map f) (evenLinear_map g)
    (fun b => h _ _ _ (entry s a b c)))

def totalOver (f : Over F G P P') : total P ⟶ total P' :=
  ⟨F ⊗ₘ opp.map G, f.hom⟩

lemma Intertwines.over {s : KernelPairings.BalancedPairing P Q R}
    {t : KernelPairings.BalancedPairing P' Q' R'}
    {u : Over F G P P'} {v : Over G H Q Q'} {w : Over F H R R'}
    (e : s.Intertwines t u v w) :
    s.pairingFamily.Intertwines t.pairingFamily (totalOver u) (totalOver v) (totalOver w) :=
  intertwines (fun a b c => ⟨_, t.entry (F.obj a) (G.obj b) (H.obj c), e a b c⟩)

def fiberMap {P₂ : Kernel A B} (f : P ⟶ P₂) :
    total P ⟶ total P₂ := ⟨𝟙 _, f⟩

lemma intertwines_map {P₂ : Kernel A B} {Q₂ : Kernel B C} {R₂ : Kernel A C}
    {s : KernelPairings.BalancedPairing P Q R} {t : KernelPairings.BalancedPairing P₂ Q₂ R₂}
    {f : P ⟶ P₂} {g : Q ⟶ Q₂} {h : R ⟶ R₂}
    (e : ∀ a b c, (s.fiberPairing a b c).Intertwines (t.fiberPairing a b c)
      (component f a b) (component g b c) (component h a c)) :
    s.pairingFamily.Intertwines t.pairingFamily (fiberMap f) (fiberMap g) (fiberMap h) :=
  intertwines (fun a b c => ⟨_, t.entry a b c, e a b c⟩)

end BalancedPairing

/-! ## Split over two maps to products -/

variable {A₁ A₂ B₁ B₂ C₁ C₂ : DG.DGCat}

abbrev Split (F : A ⟶ A₁ ⊗ A₂) (G : B ⟶ B₁ ⊗ B₂)
    (P : Kernel A B) (P₁ : Kernel A₁ B₁) (P₂ : Kernel A₂ B₂) :=
  P ⟶ pullTensor F G P₁ P₂

variable {F : A ⟶ A₁ ⊗ A₂} {G : B ⟶ B₁ ⊗ B₂} {H : C ⟶ C₁ ⊗ C₂}
  {P : Kernel A B} {Q : Kernel B C} {R : Kernel A C}
  {P₁ : Kernel A₁ B₁} {Q₁ : Kernel B₁ C₁} {R₁ : Kernel A₁ C₁}
  {P₂ : Kernel A₂ B₂} {Q₂ : Kernel B₂ C₂} {R₂ : Kernel A₂ C₂}

def totalSplit (f : Split F G P P₁ P₂) :
    total P ⟶ total P₁ ⊗ total P₂ :=
  ⟨splitBase F G, f⟩

namespace BalancedPairing

/-- Tensor pairing at a triple of images. -/
def alongTensor (F : A ⟶ A₁ ⊗ A₂) (G : B ⟶ B₁ ⊗ B₂) (H : C ⟶ C₁ ⊗ C₂)
    (s₁ : KernelPairings.BalancedPairing P₁ Q₁ R₁) (s₂ : KernelPairings.BalancedPairing P₂ Q₂ R₂)
      (a b c) :
    FiberPairing (pullTensorSpace F G P₁ P₂ a b) (pullTensorSpace G H Q₁ Q₂ b c)
      (pullTensorSpace F H R₁ R₂ a c) :=
  (s₁.fiberPairing (F.obj a).1 (G.obj b).1 (H.obj c).1).box
    (s₂.fiberPairing (F.obj a).2 (G.obj b).2 (H.obj c).2)

def SplitCompatible (s : KernelPairings.BalancedPairing P Q R)
    (s₁ : KernelPairings.BalancedPairing P₁ Q₁ R₁) (s₂ : KernelPairings.BalancedPairing P₂ Q₂ R₂)
    (f : Split F G P P₁ P₂) (g : Split G H Q Q₁ Q₂) (h : Split F H R R₁ R₂) : Prop :=
  ∀ a b c, (s.fiberPairing a b c).Intertwines (alongTensor F G H s₁ s₂ a b c)
    (pullTensorApp f a b) (pullTensorApp g b c) (pullTensorApp h a c)

variable {s : KernelPairings.BalancedPairing P Q R} {s₁ : KernelPairings.BalancedPairing P₁ Q₁ R₁}
  {s₂ : KernelPairings.BalancedPairing P₂ Q₂ R₂}
  {f : Split F G P P₁ P₂} {g : Split G H Q Q₁ Q₂} {h : Split F H R R₁ R₂}

lemma splitCompatible_iff :
    s.SplitCompatible s₁ s₂ f g h ↔
    s.Intertwines (s₁.tensor s₂) (ofPullTensor f) (ofPullTensor g) (ofPullTensor h) := .rfl

lemma entry_along (f : Split F G P P₁ P₂) (g : Split G H Q Q₁ Q₂) (h : Split F H R R₁ R₂)
    (s₁ : KernelPairings.BalancedPairing P₁ Q₁ R₁) (s₂ : KernelPairings.BalancedPairing P₂ Q₂ R₂)
      (a b c) :
    (s₁.pairingFamily.box s₂.pairingFamily).holds (mapObj (totalSplit f) (a, b))
      (mapObj (totalSplit g) (b, c))
      (mapObj (totalSplit h) (a, c)) (alongTensor F G H s₁ s₂ a b c) :=
  PairingFamily.holds_box (s₁.entry (F.obj a).1 (G.obj b).1 (H.obj c).1)
    (s₂.entry (F.obj a).2 (G.obj b).2 (H.obj c).2)

lemma SplitCompatible.total_commutes (e : s.SplitCompatible s₁ s₂ f g h) :
    s.pairingFamily.Intertwines (s₁.pairingFamily.box s₂.pairingFamily) (totalSplit f)
      (totalSplit g) (totalSplit h) :=
  intertwines (fun a b c => ⟨_, entry_along f g h s₁ s₂ a b c, e a b c⟩)

def combineSplit (s₁ : KernelPairings.BalancedPairing P₁ Q₁ R₁)
    (s₂ : KernelPairings.BalancedPairing P₂ Q₂ R₂)
    (f : Split F G P P₁ P₂) (g : Split G H Q Q₁ Q₂) : Split F H (P ⋄ Q) R₁ R₂ :=
  toPullTensor ((s₁.tensor s₂).combine (ofPullTensor f) (ofPullTensor g))

lemma intertwines_combineSplit (s₁ : KernelPairings.BalancedPairing P₁ Q₁ R₁)
    (s₂ : KernelPairings.BalancedPairing P₂ Q₂ R₂)
    (f : Split F G P P₁ P₂) (g : Split G H Q Q₁ Q₂) :
    (universal P Q).SplitCompatible s₁ s₂ f g (combineSplit s₁ s₂ f g) :=
  splitCompatible_iff.mpr (intertwines_combine (s₁.tensor s₂) (ofPullTensor f) (ofPullTensor g))

end BalancedPairing

end

end OAI.CategoryTheory.DG.KernelPairings

namespace OAI.CategoryTheory.DG.KernelPairings

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Grassmann

open _root_.OAI.CategoryTheory.DG.DGCat
open Kernel (diagonal)

variable {A B C D : DG.DGCat}

namespace BalancedPairing

/-! ## Unitors as folds -/

open DGModule.compose (leftUnitor rightUnitor send_leftUnitor send_rightUnitor)

lemma intertwines_fold {P : Kernel A B} {Q : Kernel B C} {R : Kernel A C}
    (s : KernelPairings.BalancedPairing P Q R) :
    (universal P Q).pairingFamily.Intertwines s.pairingFamily (𝟙 _) (𝟙 _) (fiberMap s.fold) :=
  intertwines_map (f := 𝟙 _) (g := 𝟙 _) (fun a b c p q =>
    (s.send_fold a b c p q).trans (by rw [show component (𝟙 P) a b = 𝟙 _ from rfl,
      show component (𝟙 Q) b c = 𝟙 _ from rfl, Grassmann.map_id, Grassmann.map_id]))

lemma fold_unitL (P : Kernel A B) :
    (unitL P).fold = (leftUnitor P).hom :=
  DGModule.compose.ext fun a b c p q =>
    ((unitL P).send_fold a b c p q).trans (send_leftUnitor P a b c p q).symm

lemma fold_unitR (P : Kernel A B) :
    (unitR P).fold = (rightUnitor P).hom :=
  DGModule.compose.ext fun a b c p q =>
    ((unitR P).send_fold a b c p q).trans (send_rightUnitor P a b c p q).symm

lemma intertwines_unitL (P : Kernel A B) :
    (universal (Kernel.diagonal A) P).pairingFamily.Intertwines (unitL P).pairingFamily
      (𝟙 _) (𝟙 _) (fiberMap (leftUnitor P).hom) :=
  fold_unitL P ▸ (unitL P).intertwines_fold

lemma intertwines_unitR (P : Kernel A B) :
    (universal P (Kernel.diagonal B)).pairingFamily.Intertwines (unitR P).pairingFamily
      (𝟙 _) (𝟙 _) (fiberMap (rightUnitor P).hom) :=
  fold_unitR P ▸ (unitR P).intertwines_fold

end BalancedPairing

structure Unital {M : Kernel A A} (S : KernelPairings.BalancedPairing M M M)
    (η : diagonal A ⟶ M) : Prop where
  left (a b c) :
    (KernelPairings.left M a b c).Intertwines (S.fiberPairing a b c)
      (component η a b) (𝟙 _) (𝟙 _)
  right (a b c) :
    (KernelPairings.right M a b c).Intertwines (S.fiberPairing a b c)
      (𝟙 _) (component η b c) (𝟙 _)
  assoc (a b c d) :
    FiberPairing.AssocOver (S.fiberPairing a b c) (S.fiberPairing a c d)
      (S.fiberPairing b c d) (S.fiberPairing a b d) (𝟙 _)

lemma unital_diag (A : DG.DGCat) : Unital (BalancedPairing.diagonal A) (𝟙 _) where
  left a b c := by rw [left_diag]; exact FiberPairing.intertwines_id (KernelPairings.mul A a b c)
  right a b c := by rw [right_diag]; exact FiberPairing.intertwines_id (KernelPairings.mul A a b c)
  assoc a b c d := FiberPairing.assocOver_id.mpr (BalancedPairing.square_mul a b c d)

def monadPairing (F : A ⟶ B) : KernelPairings.BalancedPairing
    (restrict F F (diagonal B))
    (restrict F F (diagonal B))
    (restrict F F (diagonal B)) :=
  (BalancedPairing.diagonal B).res F F F

lemma unital_monadPairing (F : A ⟶ B)
    (η : diagonal A ⟶ restrict F F (diagonal B))
    (e : ∀ a b, component η a b = mapHom F a b) :
    Unital (monadPairing F) η where
  left a b c := by
    intro p q
    rw [left_restrict, left_diag]
    simp only [map_id, e]
    rfl
  right a b c := by
    intro p q
    rw [right_restrict, right_diag]
    simp only [map_id, e]
    rfl
  assoc a b c d :=
    (unital_diag B).assoc (F.obj a) (F.obj b) (F.obj c) (F.obj d)

/-! ## Action compatibility -/

section

variable {F : A ⟶ C} {G : B ⟶ D} {P : Kernel A B} {Q : Kernel C D}

def OnHom (u : Over F F (diagonal A) (diagonal C)) : Prop :=
  ∀ a b, overComponent u a b = mapHom F a b

lemma OnHom.left {u : Over F F (diagonal A) (diagonal C)} (e : OnHom u)
    (v : Over F G P Q) : (BalancedPairing.unitL P).Intertwines (BalancedPairing.unitL Q) u v v := by
  intro a b c
  rw [e]; exact intertwines_left v a b c

lemma OnHom.right {u : Over G G (diagonal B) (diagonal D)} (e : OnHom u)
    (v : Over F G P Q) : (BalancedPairing.unitR P).Intertwines (BalancedPairing.unitR Q) v u v := by
  intro a b c
  rw [e]; exact intertwines_right v a b c

end

section
variable {E : DG.DGCat} {F : A ⟶ E ⊗ C} {G : B ⟶ E ⊗ D}
  {M : Kernel E E} {S : KernelPairings.BalancedPairing M M M} {η : diagonal E ⟶ M}

def IsUnitSplit (η : diagonal E ⟶ M)
    (u : Split F F (diagonal A) M (diagonal C)) : Prop :=
  ∀ a b, pullTensorApp u a b = mapHom F a b ≫ (component η (F.obj a).1 (F.obj b).1 ⊗ₘ 𝟙 _)

variable {P : Kernel A B} {Q : Kernel C D}

namespace Unital

variable (un : Unital S η)
include un

private lemma tensor_left (Q : Kernel C D) (a b c) :
    (KernelPairings.left (KernelPairings.tensor M Q) a b c).Intertwines
      ((S.fiberPairing a.1 b.1 c.1).box (KernelPairings.left Q a.2 b.2 c.2))
      (component η a.1 b.1 ⊗ₘ 𝟙 _) (𝟙 _) (𝟙 _) := by
  rcases a with ⟨a, i⟩; rcases b with ⟨b, j⟩; rcases c with ⟨c, k⟩
  rw [left_tensor]
  simpa only [id_tensorHom_id] using!
    (un.left a b c).box (FiberPairing.intertwines_id (KernelPairings.left Q i j k))

private lemma tensor_right (Q : Kernel C D) (a b c) :
    (KernelPairings.right (KernelPairings.tensor M Q) a b c).Intertwines
      ((S.fiberPairing a.1 b.1 c.1).box (KernelPairings.right Q a.2 b.2 c.2))
      (𝟙 _) (component η b.1 c.1 ⊗ₘ 𝟙 _) (𝟙 _) := by
  rcases a with ⟨a, i⟩; rcases b with ⟨b, j⟩; rcases c with ⟨c, k⟩
  rw [right_tensor]
  simpa only [id_tensorHom_id] using!
    (un.right a b c).box (FiberPairing.intertwines_id (KernelPairings.right Q i j k))

lemma splitCompatible_left {u : Split F F (diagonal A) M (diagonal C)} (e : IsUnitSplit η u)
    (v : Split F G P M Q) :
    (BalancedPairing.unitL P).SplitCompatible S (BalancedPairing.unitL Q) u v v := by
  intro a b c
  rw [e]
  have h := (intertwines_left (ofPullTensor v) a b c).comp
    (un.tensor_left Q (F.obj a) (F.obj b) (G.obj c))
  rw [Category.comp_id, Category.comp_id] at h
  exact h

lemma splitCompatible_right {u : Split G G (diagonal B) M (diagonal D)} (e : IsUnitSplit η u)
    (v : Split F G P M Q) :
    (BalancedPairing.unitR P).SplitCompatible S (BalancedPairing.unitR Q) v u v := by
  intro a b c
  rw [e]
  have h := (intertwines_right (ofPullTensor v) a b c).comp
    (un.tensor_right Q (F.obj a) (G.obj b) (G.obj c))
  rw [Category.comp_id, Category.comp_id] at h
  exact h

end Unital
end

def Commutes {P Q : Kernel A B} {P' Q' : Kernel C D}
    {F : A ⟶ C} {G : B ⟶ D}
    (f : Over F G P P') (g : Over F G Q Q')
    (α : P ⟶ Q) (β : P' ⟶ Q') : Prop :=
  ∀ a b, component α a b ≫ overComponent g a b =
    overComponent f a b ≫ component β (F.obj a) (G.obj b)

def SplitSquare {E : DG.DGCat} {P Q : Kernel A B} {P' Q' : Kernel C D}
    {F : A ⟶ E ⊗ C} {G : B ⟶ E ⊗ D} {H : Kernel E E}
    (f : Split F G P H P') (g : Split F G Q H Q')
    (α : P ⟶ Q) (β : P' ⟶ Q') : Prop :=
  ∀ a b, component α a b ≫ pullTensorApp g a b =
    pullTensorApp f a b ≫ (𝟙 _ ⊗ₘ component β _ _)

/-! ## Associator -/

namespace BalancedPairing

variable {P : Kernel A B} {Q : Kernel B C} {R : Kernel C D}
  {X : Kernel A C} {Y : Kernel B D} {L M : Kernel A D}
  {s : KernelPairings.BalancedPairing P Q X} {t : KernelPairings.BalancedPairing X R L}
    {u : KernelPairings.BalancedPairing Q R Y} {v : KernelPairings.BalancedPairing P Y M}
  {α : L ⟶ M}

def AssocOver (s : KernelPairings.BalancedPairing P Q X) (t : KernelPairings.BalancedPairing X R L)
    (u : KernelPairings.BalancedPairing Q R Y) (v : KernelPairings.BalancedPairing P Y M)
    (α : L ⟶ M) : Prop :=
  ∀ a b c d, FiberPairing.AssocOver (s.fiberPairing a b c) (t.fiberPairing a c d)
    (u.fiberPairing b c d) (v.fiberPairing a b d) (component α a d)

lemma JointlyEpic.two {a d} {Z : Cochain} {f g : cell L a d ⟶ Z}
    (ps : s.JointlyEpic) (pt : t.JointlyEpic)
    (eq : ∀ b c p q r, Grassmann.map f ((t.fiberPairing a c d).op ((s.fiberPairing a b c).op p q)
          r) =
      Grassmann.map g ((t.fiberPairing a c d).op ((s.fiberPairing a b c).op p q) r)) :
    f = g := by
  refine faithful (pt _ _ _ _ (evenLinear_map f) (evenLinear_map g) ?_)
  intro c x r
  revert x
  exact ps _ _ _ _ (by point_spine_rw) (by point_spine_rw) (fun b p q => eq b c p q r)

open DGModule.compose (associator send_associator)

lemma assocOver (P : Kernel A B) (Q : Kernel B C) (R : Kernel C D) :
    AssocOver (universal P Q) (universal _ R) (universal Q R) (universal P _)
      (associator P Q R).hom :=
  send_associator P Q R

lemma assocOver_unital {H : Kernel A A} {S : KernelPairings.BalancedPairing H H H}
    {η : Kernel.diagonal A ⟶ H}
    (h : Unital S η) : S.AssocOver S S S (𝟙 H) :=
  h.assoc

variable {A' B' C' D' : DG.DGCat}
  {P' : Kernel A' B'} {Q' : Kernel B' C'} {R' : Kernel C' D'}
  {X' : Kernel A' C'} {Y' : Kernel B' D'} {L' M' : Kernel A' D'}
  {s' : KernelPairings.BalancedPairing P' Q' X'} {t' : KernelPairings.BalancedPairing X' R' L'}
    {u' : KernelPairings.BalancedPairing Q' R' Y'} {v' : KernelPairings.BalancedPairing P' Y' M'}
  {α' : L' ⟶ M'}

lemma AssocOver.assoc_total {F : A ⟶ A'} {G : B ⟶ B'} {I : C ⟶ C'} {J : D ⟶ D'}
    {p : Over F G P P'} {q : Over G I Q Q'} {r : Over I J R R'}
    {x : Over F I X X'} {y : Over G J Y Y'} {l : Over F J L L'} {m : Over F J M M'}
    (h : AssocOver s t u v α) (h' : AssocOver s' t' u' v' α')
    (ps : s.JointlyEpic) (pt : t.JointlyEpic)
    (hs : s.Intertwines s' p q x) (ht : t.Intertwines t' x r l)
    (hu : u.Intertwines u' q r y) (hv : v.Intertwines v' p y m) :
    Commutes l m α α' :=
  fun a d => ps.two pt fun b c =>
    FiberPairing.AssocOver.square (h a b c d) (h' _ _ _ _)
      (hs a b c) (ht a c d) (hu b c d) (hv a b d)

lemma AssocOver.splitCompatible {E : DG.DGCat} {H : Kernel E E}
    {S : KernelPairings.BalancedPairing H H H}
    {F : A ⟶ E ⊗ A'} {G : B ⟶ E ⊗ B'} {I : C ⟶ E ⊗ C'} {J : D ⟶ E ⊗ D'}
    {p : Split F G P H P'} {q : Split G I Q H Q'} {r : Split I J R H R'}
    {x : Split F I X H X'} {y : Split G J Y H Y'}
    {l : Split F J L H L'} {m : Split F J M H M'}
    (h : AssocOver s t u v α) (h' : AssocOver s' t' u' v' α')
    (cap : AssocOver S S S S (𝟙 _)) (ps : s.JointlyEpic) (pt : t.JointlyEpic)
    (hs : s.SplitCompatible S s' p q x) (ht : t.SplitCompatible S t' x r l)
    (hu : u.SplitCompatible S u' q r y) (hv : v.SplitCompatible S v' p y m) :
    SplitSquare l m α α' :=
  fun a d => ps.two pt fun b c =>
    FiberPairing.AssocOver.square (h a b c d)
      ((cap _ _ _ _).box (h' _ _ _ _))
      (hs a b c) (ht a c d) (hu b c d) (hv a b d)

end BalancedPairing

open BalancedPairing

lemma Commutes.total_commutes {P Q : Kernel A B} {P' Q' : Kernel C D}
    {F : A ⟶ C} {G : B ⟶ D}
    {f : Over F G P P'} {g : Over F G Q Q'}
    {α : P ⟶ Q} {β : P' ⟶ Q'}
    (h : Commutes f g α β) :
    totalOver f ≫ fiberMap β = fiberMap α ≫ totalOver g :=
  TotalRepOver.hom_ext rfl (fun x => heq_of_eq (h x.1 x.2).symm)

lemma SplitSquare.total_commutes {E : DG.DGCat} {P Q : Kernel A B} {P' Q' : Kernel C D}
    {F : A ⟶ E ⊗ C} {G : B ⟶ E ⊗ D} {H : Kernel E E}
    {f : Split F G P H P'} {g : Split F G Q H Q'}
    {α : P ⟶ Q} {β : P' ⟶ Q'}
    (h : SplitSquare f g α β) :
    fiberMap α ≫ totalSplit g =
      totalSplit f ≫ (𝟙 _ ⊗ₘ fiberMap β) :=
  TotalRepOver.hom_ext (by
    rw [id_tensorHom]
    change (𝟙 _ ≫ splitBase F G) = splitBase F G ≫ (_ ◁ 𝟙 _)
    rw [whiskerLeft_id, Category.id_comp, Category.comp_id])
    (fun x => heq_of_eq (h x.1 x.2))

end

end OAI.CategoryTheory.DG.KernelPairings
