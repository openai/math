import OAI.CategoryTheory.DG.Kernel.BarAugmentation

/-!
Families of bilinear pairings on the fibers of kernels detect commutative diagrams of maps.
-/

/-! Pairing calculus on chain complexes. -/

namespace OAI.CategoryTheory.DG.KernelPairings

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Grassmann

structure FiberPairing (A B C : Cochain) where
  op : Grassmann A → Grassmann B → Grassmann C
  left (y) : EvenLinear (fun x => op x y)
  right (x) : EvenLinear (op x)
  equivariant (t : Symmetry) (x y) : transform t (op x y) = op (transform t x) (transform t y)

namespace FiberPairing

attribute [fun_prop] left right

variable {A B C A' B' C' A'' B'' C'' : Cochain}

lemma ext {s t : FiberPairing A B C} (h : ∀ x y, s.op x y = t.op x y) : s = t := by
  cases s; cases t; congr; exact funext fun x => funext (h x)

def of (f : A ⊗ B ⟶ C) : FiberPairing A B C where
  op x y := Grassmann.map f (pair x y)
  left _ := by point_spine_rw
  right _ := by point_spine_rw
  equivariant := by point_spine_rw [transform_map, transform_pair]

def arrow (s : FiberPairing A B C) : A ⊗ B ⟶ C :=
  pairingMap s.op s.left s.right s.equivariant

lemma map_arrow (s : FiberPairing A B C) (x y) : Grassmann.map s.arrow (pair x y) = s.op x y :=
  map_pairingMap ..

def box (s : FiberPairing A B C) (t : FiberPairing A' B' C') :
    FiberPairing (A ⊗ A') (B ⊗ B') (C ⊗ C') :=
  of (tensorδ .. ≫ (s.arrow ⊗ₘ t.arrow))

lemma op_box (s : FiberPairing A B C) (t : FiberPairing A' B' C') (x x' y y') :
    (s.box t).op (pair x x') (pair y y') = pair (s.op x y) (t.op x' y') := by
  simp [box, of, tensorδ, map_arrow]

def scalar : FiberPairing (𝟙_ Cochain) (𝟙_ Cochain) (𝟙_ Cochain) :=
  of (λ_ _).hom

lemma op_scalar : scalar.op unitVec unitVec = unitVec :=
  map_leftUnitor unitVec

lemma ext_box {s t : FiberPairing (A ⊗ A') (B ⊗ B') C}
    (h : ∀ x x' y y', s.op (pair x x') (pair y y') = t.op (pair x x') (pair y y')) :
    s = t := by
  apply FiberPairing.ext
  intro z w; revert z
  refine pair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro x x'; revert w
  exact pair_ext (by point_spine_rw) (by point_spine_rw) (h x x')

/-- A triple of maps preserving a binary dg operation. -/
def Intertwines (s : FiberPairing A B C) (s' : FiberPairing A' B' C')
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') : Prop :=
  ∀ x y, Grassmann.map h (s.op x y) = s'.op (Grassmann.map f x) (Grassmann.map g y)

lemma intertwines_id (s : FiberPairing A B C) : Intertwines s s (𝟙 _) (𝟙 _) (𝟙 _) := by
  simp [Intertwines]

lemma intertwines_box {s : FiberPairing (A ⊗ A') (B ⊗ B') C} {t : FiberPairing A'' B'' C''}
    {f : A ⊗ A' ⟶ A''} {g : B ⊗ B' ⟶ B''} {h : C ⟶ C''}
    (e : ∀ x x' y y', Grassmann.map h (s.op (pair x x') (pair y y')) =
      t.op (Grassmann.map f (pair x x')) (Grassmann.map g (pair y y'))) :
    Intertwines s t f g h := by
  intro z w; revert z
  refine pair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro x x'; revert w
  exact pair_ext (by point_spine_rw) (by point_spine_rw) (e x x')

namespace Intertwines
variable {s : FiberPairing A B C} {s' : FiberPairing A' B' C'}
  {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}

lemma w (p : s.Intertwines s' f g h) (x y) :
    Grassmann.map h (s.op x y) = s'.op (Grassmann.map f x) (Grassmann.map g y) := p x y

lemma comp {s'' : FiberPairing A'' B'' C''} {f' : A' ⟶ A''} {g' : B' ⟶ B''} {h' : C' ⟶ C''}
    (p : s.Intertwines s' f g h) (q : s'.Intertwines s'' f' g' h') :
    s.Intertwines s'' (f ≫ f') (g ≫ g') (h ≫ h') := by
  simp [Intertwines, p.w, q.w]

lemma box {X Y Z X' Y' Z' : Cochain} {t : FiberPairing X Y Z} {t' : FiberPairing X' Y' Z'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} (p : s.Intertwines s' f g h)
      (q : t.Intertwines t' a b c) :
    (s.box t).Intertwines (s'.box t') (f ⊗ₘ a) (g ⊗ₘ b) (h ⊗ₘ c) := by
  apply intertwines_box
  simp [op_box, p.w, q.w]

end Intertwines

lemma intertwines_assoc (s : FiberPairing A B C) (t : FiberPairing A' B' C')
    (u : FiberPairing A'' B'' C'') :
    ((s.box t).box u).Intertwines (s.box (t.box u))
      (α_ _ _ _).hom (α_ _ _ _).hom (α_ _ _ _).hom := by
  apply intertwines_box
  intro x x'' y y''
  revert x; refine pair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro x x'; revert y; refine pair_ext (by point_spine_rw) (by point_spine_rw) ?_
  simp [op_box]

lemma intertwines_insert (s : FiberPairing A B C) :
    s.Intertwines (scalar.box s) (λ_ _).inv (λ_ _).inv (λ_ _).inv := by
  simp [Intertwines, op_box, op_scalar]

/-! ## Associativity -/

variable {X Y U V : Cochain}

/-- Associativity-shaped compatibility, with comparison `a`. -/
def AssocOver (s : FiberPairing A B X) (t : FiberPairing X C U)
    (p : FiberPairing B C Y) (q : FiberPairing A Y V) (a : U ⟶ V) : Prop :=
  ∀ x y z, Grassmann.map a (t.op (s.op x y) z) = q.op x (p.op y z)

namespace AssocOver

variable {s : FiberPairing A B X} {t : FiberPairing X C U}
  {p : FiberPairing B C Y} {q : FiberPairing A Y V} {a : U ⟶ V}
  {X' Y' U' V' : Cochain}
  {s' : FiberPairing A' B' X'} {t' : FiberPairing X' C' U'}
  {p' : FiberPairing B' C' Y'} {q' : FiberPairing A' Y' V'} {a' : U' ⟶ V'}

lemma w (h : AssocOver s t p q a) (x y z) :
    Grassmann.map a (t.op (s.op x y) z) = q.op x (p.op y z) := h x y z

lemma box (e : AssocOver s t p q a) (e' : AssocOver s' t' p' q' a') :
    AssocOver (s.box s') (t.box t') (p.box p') (q.box q') (a ⊗ₘ a') := by
  intro x y z; revert x; refine pair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro x x'; revert y; refine pair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro y y'; revert z; refine pair_ext (by point_spine_rw) (by point_spine_rw) ?_
  simp [op_box, e.w, e'.w]

lemma square {f g h i j u v}
    (e : AssocOver s t p q a) (e' : AssocOver s' t' p' q' a')
    (S : Intertwines s s' f g i) (T : Intertwines t t' i h u)
    (P : Intertwines p p' g h j) (Q : Intertwines q q' f j v)
    (x y z) :
    Grassmann.map (a ≫ v) (t.op (s.op x y) z) = Grassmann.map (u ≫ a') (t.op (s.op x y) z) := by
  simp [S.w, T.w, P.w, Q.w, e.w, e'.w]

end AssocOver

end FiberPairing

end

end OAI.CategoryTheory.DG.KernelPairings

/-! A criterion for commutative diagrams of dg representations. -/

namespace OAI.CategoryTheory.DG.KernelPairings

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Grassmann

private abbrev BaseObj (X : TotalRep) := X.base.Obj

private abbrev space (X : TotalRep) := X.rep.C

def mapObj {X Y : TotalRep} (f : X ⟶ Y) (x : BaseObj X) : BaseObj Y :=
  f.base.obj x

def fiber {X Y : TotalRep} (f : X ⟶ Y) (x : BaseObj X) : space X x ⟶ space Y (mapObj f x) :=
  f.app x

/-- Pairings, at most one for each triple of indices. -/
structure PairingFamily (X Y Z : TotalRep) where
  holds : ∀ x y z, FiberPairing (space X x) (space Y y) (space Z z) → Prop
  unique : ∀ {x y z a b}, holds x y z a → holds x y z b → a = b

namespace PairingFamily

variable {X Y Z X' Y' Z' X'' Y'' Z'' : TotalRep}

def Intertwines (s : PairingFamily X Y Z) (s' : PairingFamily X' Y' Z')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') : Prop :=
  ∀ x y z a, s.holds x y z a →
    ∃ b, s'.holds (mapObj f x) (mapObj g y) (mapObj h z) b ∧
      a.Intertwines b (fiber f x) (fiber g y) (fiber h z)

variable {s : PairingFamily X Y Z} {s' : PairingFamily X' Y' Z'} {s'' : PairingFamily X'' Y'' Z''}
  {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}

lemma intertwines_id (s : PairingFamily X Y Z) : s.Intertwines s (𝟙 _) (𝟙 _) (𝟙 _) :=
  fun _ _ _ a h => ⟨a, h, a.intertwines_id⟩

lemma Intertwines.comp {u : X' ⟶ X''} {v : Y' ⟶ Y''} {w : Z' ⟶ Z''}
    (p : s.Intertwines s' f g h) (q : s'.Intertwines s'' u v w) :
    s.Intertwines s'' (f ≫ u) (g ≫ v) (h ≫ w) := by
  intro x y z a ha
  obtain ⟨b, hb, r⟩ := p _ _ _ _ ha
  obtain ⟨c, hc, t⟩ := q _ _ _ _ hb
  exact ⟨c, hc, r.comp t⟩

def Presents (s : PairingFamily X Y Z) : Prop :=
  ∀ z {C : Cochain} (u v : space Z z ⟶ C),
    (∀ x y a, s.holds x y z a →
      ∀ p q, Grassmann.map u (a.op p q) = Grassmann.map v (a.op p q)) → u = v

lemma Intertwines.eq {f' : X ⟶ X'} {g' : Y ⟶ Y'} {h' : Z ⟶ Z'}
    (p : s.Intertwines s' f g h) (q : s.Intertwines s' f' g' h')
    (gen : s.Presents) (ex : f = f') (ey : g = g') (ez : h.base = h'.base) :
    h = h' := by
  subst ex ey
  obtain ⟨k, t⟩ := h; obtain ⟨k', t'⟩ := h'
  cases ez
  congr
  apply DGModule.Hom.ext
  intro z
  refine gen z _ _ fun x y a ha u v => ?_
  obtain ⟨b, hb, r⟩ := p _ _ _ _ ha
  obtain ⟨d, hd, w⟩ := q _ _ _ _ ha
  cases s'.unique hb hd
  exact (r u v).trans (w u v).symm

/-! ## Tensor -/

def box (s : PairingFamily X Y Z) (s' : PairingFamily X' Y' Z') :
    PairingFamily (X ⊗ X') (Y ⊗ Y') (Z ⊗ Z') where
  holds x y z d :=
    ∃ a b, s.holds x.1 y.1 z.1 a ∧ s'.holds x.2 y.2 z.2 b ∧ d = a.box b
  unique := by
    rintro x y z _ _ ⟨a, b, ha, hb, rfl⟩ ⟨a', b', ha', hb', rfl⟩
    exact congrArg₂ FiberPairing.box (s.unique ha ha') (s'.unique hb hb')

lemma holds_box {x y z a} {u v w b} (p : s.holds x y z a) (q : s'.holds u v w b) :
    (s.box s').holds (x, u) (y, v) (z, w) (a.box b) :=
  ⟨_, _, p, q, rfl⟩

lemma Intertwines.box {U V W : TotalRep} {t : PairingFamily U V W}
    {u : X'' ⟶ U} {v : Y'' ⟶ V} {w : Z'' ⟶ W}
    (p : s.Intertwines s' f g h) (q : s''.Intertwines t u v w) :
    (s.box s'').Intertwines (s'.box t) (f ⊗ₘ u) (g ⊗ₘ v) (h ⊗ₘ w) := by
  rintro x y z _ ⟨a, b, ha, hb, rfl⟩
  obtain ⟨c, hc, k⟩ := p _ _ _ _ ha
  obtain ⟨d, hd, l⟩ := q _ _ _ _ hb
  exact ⟨_, holds_box hc hd, k.box l⟩

lemma Intertwines.left (p : s.Intertwines s' f g h) (t : PairingFamily X'' Y'' Z'') :
    (t.box s).Intertwines (t.box s') (X'' ◁ f) (Y'' ◁ g) (Z'' ◁ h) := by
  simpa only [id_tensorHom] using (intertwines_id t).box p

lemma Intertwines.right (p : s.Intertwines s' f g h) (t : PairingFamily X'' Y'' Z'') :
    (s.box t).Intertwines (s'.box t) (f ▷ X'') (g ▷ Y'') (h ▷ Z'') := by
  simpa only [tensorHom_id] using p.box (intertwines_id t)

def trivial : PairingFamily (𝟙_ TotalRep) (𝟙_ TotalRep) (𝟙_ TotalRep) where
  holds _ _ _ a := a = FiberPairing.scalar
  unique p q := p.trans q.symm

lemma intertwines_assoc (s : PairingFamily X Y Z) (s' : PairingFamily X' Y' Z')
    (s'' : PairingFamily X'' Y'' Z'') :
    ((s.box s').box s'').Intertwines (s.box (s'.box s''))
      (α_ _ _ _).hom (α_ _ _ _).hom (α_ _ _ _).hom := by
  rintro x y z _ ⟨_, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
  exact ⟨_, holds_box ha (holds_box hb hc), FiberPairing.intertwines_assoc a b c⟩

lemma intertwines_insert (s : PairingFamily X Y Z) :
    s.Intertwines (trivial.box s) (λ_ _).inv (λ_ _).inv (λ_ _).inv := by
  intro x y z a ha
  have t : trivial.holds () () () FiberPairing.scalar := rfl
  exact ⟨_, holds_box t ha, FiberPairing.intertwines_insert a⟩

lemma Intertwines.to {x y z a b} (p : s.Intertwines s' f g h) (ha : s.holds x y z a)
    (hb : s'.holds (mapObj f x) (mapObj g y) (mapObj h z) b) :
    a.Intertwines b (fiber f x) (fiber g y) (fiber h z) := by
  obtain ⟨c, hc, r⟩ := p _ _ _ _ ha
  rwa [s'.unique hb hc]

lemma Intertwines.cancel {u : X' ⟶ X''} {v : Y' ⟶ Y''} {w : Z' ⟶ Z''}
    (q : s'.Intertwines s'' u v w) (p : s.Intertwines s'' (f ≫ u) (g ≫ v) (h ≫ w))
    {x y z a b} (ha : s.holds x y z a)
    (hb : s'.holds (mapObj f x) (mapObj g y) (mapObj h z) b)
    (i : IsIso (fiber w (mapObj h z))) :
    a.Intertwines b (fiber f x) (fiber g y) (fiber h z) := by
  obtain ⟨c, hc, r⟩ := q _ _ _ _ hb
  have e :
      a.Intertwines c (fiber f x ≫ fiber u _) (fiber g y ≫ fiber v _) (fiber h z ≫ fiber w _) :=
    p.to ha hc
  intro k l
  have eq := e k l
  simp only [Grassmann.map_comp, ← r.w] at eq
  simpa only [← map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id, map_id] using
    congrArg (Grassmann.map (inv (fiber w (mapObj h z)))) eq

end PairingFamily

end

end OAI.CategoryTheory.DG.KernelPairings

/-! Kernels as arrays of complexes and binary operations. -/

namespace OAI.CategoryTheory.DG.KernelPairings

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Grassmann

open _root_.OAI.CategoryTheory.DG.DGCat DGModule

variable {A B C D : DG.DGCat}

/-- Hom space in array indexing order. -/
abbrev diag (A : DG.DGCat) (a b : A.Obj) := A.homComplex b a

/-- Entry of a kernel. -/
abbrev cell (P : Kernel A B) (a : A.Obj) (b : B.Obj) := P.C (a, b)

def mul (A : DG.DGCat) (a b c : A.Obj) : FiberPairing (diag A a b) (diag A b c) (diag A a c) where
  op := Grassmann.mul
  left := evenLinear_mul_left
  right := evenLinear_mul_right
  equivariant := transform_mul

abbrev mapHom (f : A ⟶ B) (a b) : diag A a b ⟶ diag B (f.obj a) (f.obj b) :=
  viaHom f b a

lemma intertwines_mul (f : A ⟶ B) (a b c) :
    (KernelPairings.mul A a b c).Intertwines (KernelPairings.mul B _ _ _) (mapHom f a b)
      (mapHom f b c) (mapHom f a c) :=
  via_mul f

lemma mul_tensor (a b c : A.Obj) (u v w : B.Obj) :
    KernelPairings.mul (A ⊗ B) (a, u) (b, v) (c, w) = (KernelPairings.mul A a b c).box
      (KernelPairings.mul B u v w) := by
  apply FiberPairing.ext_box
  intro x y z w
  rw [FiberPairing.op_box]
  exact mul_tensorHom z w x y

lemma mul_scalar :
    KernelPairings.mul (𝟙_ DG.DGCat) () () () = FiberPairing.scalar := by
  apply FiberPairing.ext
  intro x y; revert x; refine unitVec_ext (by point_spine_rw) (by point_spine_rw) ?_
  revert y; refine unitVec_ext (by point_spine_rw) (by point_spine_rw) ?_
  rw [FiberPairing.op_scalar]
  exact ident_mul _

section

variable (P : Kernel A B)

def left (a u : A.Obj) (b : B.Obj) : FiberPairing (diag A a u) (cell P u b) (cell P a b) where
  op := act (P.column b)
  left := by point_spine_rw
  right := by point_spine_rw
  equivariant := by point_spine_rw [transform_act]

def right (a : A.Obj) (v b : B.Obj) : FiberPairing (cell P a v) (diag B v b) (cell P a b) where
  op p y := act (P.row a) (op y) p
  left := by point_spine_rw
  right := by point_spine_rw
  equivariant := by point_spine_rw [transform_act, transform_op]

lemma left_diag (a u b : A.Obj) :
    KernelPairings.left (Kernel.diagonal A) a u b = KernelPairings.mul A a u b :=
  FiberPairing.ext fun x p => TotalKernel.act_diagonal_column b x p

lemma right_diag (a v b : A.Obj) :
    KernelPairings.right (Kernel.diagonal A) a v b = KernelPairings.mul A a v b :=
  FiberPairing.ext fun p y => TotalKernel.act_diagonal_row a (op y) p

end

/-- A map of kernels over dg functors. -/
abbrev Over (F : A ⟶ C) (G : B ⟶ D) (P : Kernel A B) (Q : Kernel C D) :=
  KernelMapOver F (opp.map G) P Q

abbrev component {P Q : Kernel A B} (u : P ⟶ Q) (a b) : cell P a b ⟶ cell Q a b :=
  u.app (a, b)

section
variable {F : A ⟶ C} {G : B ⟶ D} {P : Kernel A B} {Q : Kernel C D}

abbrev overComponent (f : Over F G P Q) (a b) : cell P a b ⟶ cell Q (F.obj a) (G.obj b) :=
  f.app a b

lemma intertwines_left (f : Over F G P Q) (a u b) :
    (KernelPairings.left P a u b).Intertwines (KernelPairings.left Q _ _ _) (mapHom F a u)
      (overComponent f u b) (overComponent f a b) :=
  fun x p => f.mapFiber_column x b p

lemma intertwines_right (f : Over F G P Q) (a v b) :
    (KernelPairings.right P a v b).Intertwines (KernelPairings.right Q _ _ _) (overComponent f a v)
      (mapHom G v b) (overComponent f a b) := by
  intro p y
  have := f.mapFiber_row a (op y) p
  rw [via_opp_op] at this
  exact this

end

abbrev total (P : Kernel A B) : TotalRep := ⟨_, P⟩

/-! ## Restriction -/

def restrict (F : A ⟶ C) (G : B ⟶ D) (Q : Kernel C D) : Kernel A B :=
  DGModule.restrict (F ⊗ₘ opp.map G) Q

def resMap (F : A ⟶ C) (G : B ⟶ D) (Q : Kernel C D) :
    Over F G (KernelPairings.restrict F G Q) Q := ⟨𝟙 _⟩

lemma left_restrict (F : A ⟶ C) (G : B ⟶ D) (Q : Kernel C D) (a u b x p) :
    (KernelPairings.left (KernelPairings.restrict F G Q) a u b).op x p =
    (KernelPairings.left Q (F.obj a) (F.obj u) (G.obj b)).op (Grassmann.map (mapHom F a u) x)
      p := by
  have h : FiberPairing.Intertwines _ _ _ (𝟙 _) (𝟙 _) := intertwines_left (resMap F G Q) a u b
  simpa only [map_id] using! h x p

lemma right_restrict (F : A ⟶ C) (G : B ⟶ D) (Q : Kernel C D) (a v b p y) :
    (KernelPairings.right (KernelPairings.restrict F G Q) a v b).op p y =
    (KernelPairings.right Q (F.obj a) (G.obj v) (G.obj b)).op p
      (Grassmann.map (mapHom G v b) y) := by
  have h : FiberPairing.Intertwines _ _ (𝟙 _) _ (𝟙 _) := intertwines_right (resMap F G Q) a v b
  simpa only [map_id] using! h p y

open Functor.OplaxMonoidal

def interchange (A B C D : DG.DGCat) :
    (A ⊗ C) ⊗ opp.obj (B ⊗ D) ⟶ (A ⊗ opp.obj B) ⊗ (C ⊗ opp.obj D) :=
  (𝟙 _ ⊗ₘ δ opp _ _) ≫ tensorδ _ _ _ _

def tensor (P : Kernel A B) (Q : Kernel C D) : Kernel (A ⊗ C) (B ⊗ D) :=
  DGModule.restrict (KernelPairings.interchange A B C D) (P.externalTensor Q)

section
variable (P : Kernel A B) (Q : Kernel C D)
  {a a' : A.Obj} {b b' : B.Obj} {c c' : C.Obj} {d d' : D.Obj}

lemma via_interchange (x : GrassmannHom A a a') (y : GrassmannHom B b' b) (z : GrassmannHom C c c')
    (w : GrassmannHom D d' d) :
    via (KernelPairings.interchange A B C D) (tensorHom (tensorHom x z) (op (tensorHom y w))) =
      tensorHom (tensorHom x (op y)) (tensorHom z (op w)) := by
  unfold KernelPairings.interchange
  point_spine_rw [via_comp, via_tensorHom, via_id, via_oppTensor_inv, via_tensorδ]

lemma act_tensor (x : GrassmannHom A a a') (y : GrassmannHom B b' b) (z : GrassmannHom C c c')
    (w : GrassmannHom D d' d)
    (p : Grassmann (cell P a b)) (q : Grassmann (cell Q c d)) :
    act (KernelPairings.tensor P Q) (tensorHom (tensorHom x z) (op (tensorHom y w))) (pair p q) =
      pair (act P (tensorHom x (op y)) p) (act Q (tensorHom z (op w)) q) := by
  unfold KernelPairings.tensor
  point_spine_rw_nf [act_restrict, via_interchange]
  exact act_externalPair (M := P) (N := Q) (tensorHom x (op y)) (tensorHom z (op w)) p q

lemma left_tensor (a a' c c' b d) :
    KernelPairings.left (KernelPairings.tensor P Q) (a', c') (a, c) (b, d) =
      (KernelPairings.left P a' a b).box (KernelPairings.left Q c' c d) := by
  apply FiberPairing.ext_box
  intro x z p q
  rw [FiberPairing.op_box]
  have h := act_tensor P Q x (ident B b) z (ident D d) p q
  rw [← ident_tensorHom] at h
  simp only [KernelPairings.left, act_column]
  exact h

lemma right_tensor (a c b b' d d') :
    KernelPairings.right (KernelPairings.tensor P Q) (a, c) (b, d) (b', d') =
      (KernelPairings.right P a b b').box (KernelPairings.right Q c d d') := by
  apply FiberPairing.ext_box
  intro p q y w
  rw [FiberPairing.op_box]
  have h := act_tensor P Q (ident A a) y (ident C c) w p q
  rw [← ident_tensorHom] at h
  simp only [KernelPairings.right, act_row]
  exact h

end

/-! `splitBase` is the grid map induced between product dg categories by arrows landing in
tensor products. -/

variable {X Y : DG.DGCat} (F : X ⟶ A ⊗ C) (G : Y ⟶ B ⊗ D) (P : Kernel A B) (Q : Kernel C D)

def splitBase :
    X ⊗ opp.obj Y ⟶ (A ⊗ opp.obj B) ⊗ (C ⊗ opp.obj D) :=
  (F ⊗ₘ (opp.map G ≫ δ opp _ _)) ≫ tensorδ _ _ _ _

lemma splitBase_eq :
    splitBase F G = (F ⊗ₘ opp.map G) ≫ KernelPairings.interchange A B C D := by
  unfold KernelPairings.interchange splitBase
  rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]

def pullTensor : Kernel X Y :=
  DGModule.restrict (splitBase F G) (P.externalTensor Q)

private lemma aligned {M N : DGModule A} (w : M = N)
    {P : DGModule A} (f : P ⟶ M) {g : ∀ a, P.C a ⟶ N.C a}
    (h : ∀ a, HEq (f.app a) (g a)) :
    ∀ {a b} (x : A.homComplex a b) (p), g b ((P.act a b).e x p) = (N.act a b).e x (g a p) := by
  subst w
  intro a b x p
  rw [← eq_of_heq (h a), ← eq_of_heq (h b)]
  exact f.linear x p

private def restrictTensorEquiv {R : Kernel X Y}
    (N : DGModule ((A ⊗ opp.obj B) ⊗ C ⊗ opp.obj D)) :
    Over F G R (DGModule.restrict (KernelPairings.interchange A B C D) N) ≃
      (R ⟶ DGModule.restrict (splitBase F G) N) := by
  have e : DGModule.restrict (splitBase F G) N =
      DGModule.restrict (F ⊗ₘ opp.map G) (DGModule.restrict (KernelPairings.interchange A B C D) N) := by
    rw [splitBase_eq]
    exact DGModule.restrict_comp ..
  exact {
    toFun f := ⟨f.hom.app, aligned e.symm f.hom (fun _ => HEq.rfl)⟩
    invFun f := ⟨⟨f.app, aligned e f (fun _ => HEq.rfl)⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }

def pullTensorEquiv {R : Kernel X Y} :
    Over F G R (KernelPairings.tensor P Q) ≃ (R ⟶ pullTensor F G P Q) :=
  restrictTensorEquiv F G (P.externalTensor Q)

variable {F G P Q} {R : Kernel X Y}

def toPullTensor (f : Over F G R (KernelPairings.tensor P Q)) : R ⟶ pullTensor F G P Q :=
  pullTensorEquiv F G P Q f

def ofPullTensor (f : R ⟶ pullTensor F G P Q) : Over F G R (KernelPairings.tensor P Q) :=
  (pullTensorEquiv F G P Q).symm f

abbrev pullTensorSpace (F : X ⟶ A ⊗ C) (G : Y ⟶ B ⊗ D)
    (P : Kernel A B) (Q : Kernel C D) (x : X.Obj) (y : Y.Obj) :=
  cell P (F.obj x).1 (G.obj y).1 ⊗ cell Q (F.obj x).2 (G.obj y).2

def pullTensorApp (f : R ⟶ pullTensor F G P Q) (x y) : cell R x y ⟶ pullTensorSpace F G P Q x y :=
  f.app (x, y)

def tensorApp (f : Over F G R (KernelPairings.tensor P Q)) (x y) :
    cell R x y ⟶ pullTensorSpace F G P Q x y :=
  overComponent f x y

lemma app_of (f : R ⟶ pullTensor F G P Q) :
    tensorApp (ofPullTensor f) = pullTensorApp f := rfl

end

end OAI.CategoryTheory.DG.KernelPairings
