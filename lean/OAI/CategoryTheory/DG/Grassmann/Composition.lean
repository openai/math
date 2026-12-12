import OAI.CategoryTheory.DG.DGCat.Opposite
import OAI.CategoryTheory.DG.Grassmann.Tensor

/-!
Envelopes of hom complexes form the morphism spaces of an ordinary category. Composition respects
tensor products and opposites.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

/-- Point arrows. -/
abbrev GrassmannHom (A : DG.DGCat) (a b : A.Obj) := Grassmann (A.homComplex a b)

namespace Grassmann
section
variable {A B C : DG.DGCat} {a b c d : A.Obj}

def ident (A : DG.DGCat) (a : A.Obj) : GrassmannHom A a a := monomial ∅ (A.unit a)

lemma coeff_ident : coeff ∅ (ident A a) = A.unit a :=
  coeff_same (paritySign_invariant A.unit_deg)

@[simp] lemma transform_ident (t : Symmetry) : transform t (ident A a) = ident A a :=
  transform_invariant A.unit_deg (A.unit_closed _) t

def mul (y : GrassmannHom A b c) (x : GrassmannHom A a b) : GrassmannHom A a c :=
  bi (A.comp a b c) y x

scoped infixr:70 " ⋄ₛ " => mul

@[fun_prop] lemma evenLinear_mul_left (x : GrassmannHom A a b) :
    EvenLinear (fun y : GrassmannHom A b c => y ⋄ₛ x) := evenLinear_bi_left _ _

@[fun_prop] lemma evenLinear_mul_right (y : GrassmannHom A b c) :
    EvenLinear (fun x : GrassmannHom A a b => y ⋄ₛ x) := evenLinear_bi_right _ _

@[simp] lemma transform_mul (t : Symmetry) (y : GrassmannHom A b c) (x : GrassmannHom A a b) :
    transform t (y ⋄ₛ x) = transform t y ⋄ₛ transform t x := transform_bi ..

@[simp] lemma ident_mul (x : GrassmannHom A a b) : ident A b ⋄ₛ x = x :=
  (left_unit_iff _ A.unit_deg).mpr (fun _ => A.comp_id _) _

@[simp] lemma mul_ident (x : GrassmannHom A a b) : x ⋄ₛ ident A a = x :=
  (right_unit_iff _ A.unit_deg).mpr (fun _ => A.id_comp _) _

@[simp] lemma mul_assoc (z : GrassmannHom A c d) (y : GrassmannHom A b c) (x : GrassmannHom A a b) :
    (z ⋄ₛ y) ⋄ₛ x = z ⋄ₛ (y ⋄ₛ x) :=
  (assoc_iff _ _ _ _).mpr (fun _ _ _ => (A.assoc' ..).symm) z y x

abbrev viaHom (F : A ⟶ B) (a b : A.Obj) :
    A.homComplex a b ⟶ B.homComplex (F.obj a) (F.obj b) := F.map a b

def via (F : A ⟶ B) (x : GrassmannHom A a b) : GrassmannHom B (F.obj a) (F.obj b) :=
  map (viaHom F a b) x

@[fun_prop] lemma evenLinear_via (F : A ⟶ B) :
    EvenLinear (fun x : GrassmannHom A a b => via F x) := evenLinear_map _

@[simp] lemma transform_via (t : Symmetry) (F : A ⟶ B) (x : GrassmannHom A a b) :
    transform t (via F x) = via F (transform t x) := transform_map ..

lemma via_monomial (F : A ⟶ B) (s : Support) (v : A.homComplex a b) :
    via F (monomial s v) = monomial s (F.map a b v) := map_monomial _ _ _

@[simp] lemma via_ident (F : A ⟶ B) :
    via F (ident A a) = ident B (F.obj a) := by rw [ident,via_monomial,F.map_unit]; rfl

@[simp] lemma via_mul (F : A ⟶ B) (y : GrassmannHom A b c) (x : GrassmannHom A a b) :
    via F (y ⋄ₛ x) = via F y ⋄ₛ via F x :=
  (pair_naturality_iff _ _ _ _ _).mpr (fun _ _ => F.map_comp ..) y x

lemma via_id (x : GrassmannHom A a b) : via (𝟙 A) x = x := map_id x

lemma via_comp (F : A ⟶ B) (G : B ⟶ C) (x : GrassmannHom A a b) :
    via (F ≫ G) x = via G (via F x) := map_comp _ _ _

end

structure DGComposition {O : Type} (H : O → O → Cochain) where
  one (a : O) : Grassmann (H a a)
  comp {a b c} : Grassmann (H b c) → Grassmann (H a b) → Grassmann (H a c)
  transform_one (t : Symmetry) (a) : transform t (one a) = one a
  evenLinear_left {a b c} (x : Grassmann (H a b)) : EvenLinear (fun y : Grassmann (H b c) => comp y x)
  evenLinear_right {a b c} (y : Grassmann (H b c)) : EvenLinear (fun x : Grassmann (H a b) => comp y x)
  transform_comp {a b c} (t : Symmetry) (y : Grassmann (H b c)) (x : Grassmann (H a b)) :
    transform t (comp y x) = comp (transform t y) (transform t x)
  one_comp {a b} (x : Grassmann (H a b)) : comp (one b) x = x
  comp_one {a b} (x : Grassmann (H a b)) : comp x (one a) = x
  assoc {a b c d} (z : Grassmann (H c d)) (y : Grassmann (H b c)) (x : Grassmann (H a b)) :
    comp (comp z y) x = comp z (comp y x)

namespace DGComposition
variable {O : Type} {H : O → O → Cochain} (R : DGComposition H) {a b c : O}

def prod (a b c) : Pairing (H b c) (H a b) (H a c) :=
  asPair (pairingMap R.comp R.evenLinear_left R.evenLinear_right R.transform_comp)

lemma bi_prod (y : Grassmann (H b c)) (x : Grassmann (H a b)) :
    bi (R.prod a b c) y x = R.comp y x := by rw [prod,bi_asPair,map_pairingMap]

lemma deg (a) : coeff ∅ (R.one a) ∈ (H a a).G 0 :=
  invariant_mem (fun t => R.transform_one t a)

abbrev dgCat : DG.DGCat where
  Obj := O
  homComplex := H
  comp := R.prod
  assoc' z y x :=
    ((assoc_iff ..).mp (by intros; simp only [R.bi_prod, R.assoc]) z y x).symm
  units := {
    u a := coeff ∅ (R.one a)
    deg a := R.deg a
    d a := invariant_closed (fun t => R.transform_one t a)
    after a b := (left_unit_iff (R.prod a b b) (R.deg b)).mp
      (fun x => by rw [invariant_monomial (fun t => R.transform_one t b), R.bi_prod, R.one_comp])
    before a b := (right_unit_iff (R.prod a a b) (R.deg a)).mp
      (fun x => by rw [invariant_monomial (fun t => R.transform_one t a), R.bi_prod, R.comp_one])
  }

lemma ident_dgCat : ident R.dgCat a = R.one a :=
  invariant_monomial (fun t => R.transform_one t a)

lemma mul_dgCat (y : GrassmannHom R.dgCat b c) (x : GrassmannHom R.dgCat a b) :
    y ⋄ₛ x = R.comp y x := R.bi_prod ..

end DGComposition

variable {A B : DG.DGCat} {a b : A.Obj} (f : A.Obj → B.Obj)

abbrev byHom
    (g : ∀ a b, A.homComplex a b ⟶ B.homComplex (f a) (f b))
    (i : ∀ a, map (g a a) (ident A a) = ident B (f a))
    (m : ∀ {a b c} (y : GrassmannHom A b c) (x : GrassmannHom A a b),
      map (g _ _) (y ⋄ₛ x) = map (g _ _) y ⋄ₛ map (g _ _) x) :
    A ⟶ B where
  obj := f
  map := g
  map_comp := (pair_naturality_iff ..).mp m
  map_unit a := by
    have e := congrArg (coeff ∅) (i a)
    rwa [coeff_map, coeff_ident, coeff_ident] at e

variable (g : ∀ a b, GrassmannHom A a b → GrassmannHom B (f a) (f b))
  (s : ∀ a b, EvenLinear (g a b))
  (k : ∀ a b t x, transform t (g a b x) = g a b (transform t x))
  (i : ∀ a, g a a (ident A a) = ident B (f a))
  (m : ∀ {a b c} (y : GrassmannHom A b c) (x : GrassmannHom A a b),
    g _ _ (y ⋄ₛ x) = g _ _ y ⋄ₛ g _ _ x)

include i m in
def buildHom : A ⟶ B :=
  byHom f (fun a b => form (g a b) (s a b) (k a b))
    (fun a => by rw [map_form, i]) (fun y x => by simp only [map_form, m])

lemma via_buildHom (x : GrassmannHom A a b) :
    via (buildHom f g s k i m) x = g a b x :=
  @map_form _ _ _ (s a b) (k a b) x

end Grassmann

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

open Grassmann

structure GrassmannArrow (A : DG.DGCat) where
  src : A.Obj
  tgt : A.Obj
  val : GrassmannHom A src tgt

namespace GrassmannArrow
variable {A B C : DG.DGCat} {a b : A.Obj}

def map (F : A ⟶ B) (x : GrassmannArrow A) : GrassmannArrow B :=
  ⟨_, _, via F x.val⟩

def ident (A : DG.DGCat) (a : A.Obj) : GrassmannArrow A := ⟨_, _, Grassmann.ident A a⟩

@[simp] lemma map_ident (F : A ⟶ B) :
    GrassmannArrow.map F (GrassmannArrow.ident A a) = GrassmannArrow.ident B (F.obj a) :=
  congrArg (GrassmannArrow.mk _ _) (via_ident _)

@[simp] lemma map_id (x : GrassmannArrow A) : GrassmannArrow.map (𝟙 A) x = x :=
  congrArg (GrassmannArrow.mk _ _) (via_id x.val)

@[simp] lemma map_comp (F : A ⟶ B) (G : B ⟶ C) (x : GrassmannArrow A) :
    GrassmannArrow.map (F ≫ G) x = GrassmannArrow.map G (GrassmannArrow.map F x) :=
  congrArg (GrassmannArrow.mk _ _) (via_comp _ _ x.val)

lemma hom_ext {F G : A ⟶ B}
    (h : ∀ x, GrassmannArrow.map F x = GrassmannArrow.map G x) : F = G := by
  have e : F.obj = G.obj := funext fun a =>
    congrArg src (h (GrassmannArrow.ident A a))
  cases F; cases G; cases e
  refine DGCat.DGFunctor.ext' rfl fun a b => heq_of_eq ?_
  refine Grassmann.faithful fun x => ?_
  exact eq_of_heq (GrassmannArrow.mk.inj (h ⟨a, b, x⟩)).2.2

lemma val_ext {x y : GrassmannHom A a b}
    (e : (GrassmannArrow.mk a b x) = GrassmannArrow.mk a b y) : x = y :=
  eq_of_heq (GrassmannArrow.mk.inj e).2.2

lemma determining_ext {X : Cochain} {α : Type*} [Nonempty α]
    {p : α → Grassmann X} (hp : Determining p) {c d : A.Obj}
    {f : Grassmann X → GrassmannHom A a b} {g : Grassmann X → GrassmannHom A c d}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ x, GrassmannArrow.mk _ _ (f (p x)) = GrassmannArrow.mk _ _ (g (p x))) (z) :
    GrassmannArrow.mk _ _ (f z) = GrassmannArrow.mk _ _ (g z) := by
  obtain ⟨rfl, rfl, -⟩ := GrassmannArrow.mk.inj (h (Classical.ofNonempty))
  exact congrArg (GrassmannArrow.mk _ _) (hp hf hg (fun x => val_ext (h x)) z)

end GrassmannArrow

namespace Grassmann
variable {A B : DG.DGCat} {a b : A.Obj}

def rename (x : GrassmannHom A a b) {a' b'} (ha : a = a') (hb : b = b') :
    GrassmannHom A a' b' :=
  Grassmann.map (eqToHom (congrArg₂ A.homComplex ha hb)) x

@[simp] lemma rename_rfl (x : GrassmannHom A a b) : rename x rfl rfl = x :=
  Grassmann.map_id x

@[fun_prop] lemma evenLinear_rename {a' b'} (ha : a = a') (hb : b = b') :
    EvenLinear (fun x : GrassmannHom A a b => rename x ha hb) :=
  evenLinear_map _

@[simp] lemma transform_rename (t : Symmetry) (x : GrassmannHom A a b)
    {a' b'} (ha : a = a') (hb : b = b') :
    transform t (rename x ha hb) = rename (transform t x) ha hb :=
  transform_map ..

@[simp] lemma grassmannArrow_rename (x : GrassmannHom A a b)
    {a' b'} (ha : a = a') (hb : b = b') :
    GrassmannArrow.mk _ _ (rename x ha hb) = GrassmannArrow.mk _ _ x := by
  subst ha; subst hb; simp

@[simp] lemma rename_ident {a'} (ha : a = a') :
    rename (ident A a) ha ha = ident A a' := by subst ha; simp

lemma rename_mul {c} (y : GrassmannHom A b c) (x : GrassmannHom A a b)
    {a' b' c'} (ha : a = a') (hb : b = b') (hc : c = c') :
    rename (y ⋄ₛ x) ha hc = rename y hb hc ⋄ₛ rename x ha hb := by
  subst ha; subst hb; subst hc; simp

lemma map_injective {X Y : Cochain} (f : X ⟶ Y) [IsIso f] :
    Function.Injective (Grassmann.map f) :=
  Function.LeftInverse.injective (map_hom_inv (asIso f))

variable {F : A ⟶ B}

lemma grassmannArrow_injective (ho : Function.Injective F.obj)
    (hf : ∀ a b, Function.Injective (fun x : GrassmannHom A a b => via F x)) :
    Function.Injective (GrassmannArrow.map F) := by
  rintro ⟨a, b, x⟩ ⟨a', b', y⟩ h
  obtain rfl := ho (congrArg GrassmannArrow.src h)
  obtain rfl := ho (congrArg GrassmannArrow.tgt h)
  obtain rfl := hf _ _ (GrassmannArrow.val_ext h)
  rfl

/-- Build iso. Allows specifying inverse on objects. -/
def buildIso (F : A ⟶ B)
    (g : B.Obj → A.Obj)
    (l : ∀ a, g (F.obj a) = a)
    (r : ∀ c, F.obj (g c) = c)
    (v : ∀ a b, IsIso (viaHom F a b)) : A ≅ B := by
  let h (c d) (x : GrassmannHom B c d) : GrassmannHom A (g c) (g d) :=
    map (inv (viaHom F _ _)) (rename x (r c).symm (r d).symm)
  have e (c d x) : via F (h c d x) = rename x (r c).symm (r d).symm :=
    map_inv_hom (asIso (viaHom F _ _)) _
  have i (a b) : Function.Injective (fun x : GrassmannHom A a b => via F x) :=
    map_injective (viaHom F _ _)
  have hs c d : EvenLinear (h c d) := by unfold h; fun_prop
  have ht c d t x : transform t (h c d x) = h c d (transform t x) := by simp [h]
  have hu c : h c c (ident B c) = ident A (g c) := i _ _ (by simp [e])

  have hm {c d p} (y : GrassmannHom B d p) (x : GrassmannHom B c d) :
      h c p (y ⋄ₛ x) = h _ _ y ⋄ₛ h _ _ x :=
    i _ _ (by simp only [via_mul, e]; exact rename_mul ..)
  let G := buildHom g h hs ht hu hm
  have eg {c d} (x : GrassmannHom B c d) : via G x = h c d x :=
    via_buildHom ..
  have ret (x : GrassmannArrow B) : GrassmannArrow.map F (GrassmannArrow.map G x) = x := by
    change GrassmannArrow.mk _ _ (via F (via G x.val)) = x
    rw [eg]
    exact (congrArg (GrassmannArrow.mk _ _) (e _ _ x.val)).trans (grassmannArrow_rename ..)
  exact {
    hom := F
    inv := G
    hom_inv_id := GrassmannArrow.hom_ext fun x => by
      rw [GrassmannArrow.map_comp, GrassmannArrow.map_id]
      exact grassmannArrow_injective (Function.LeftInverse.injective l) i (ret _)
    inv_hom_id := GrassmannArrow.hom_ext (by simp [ret])
  }

/-- Build iso. Does not specify inverse on objects. -/
def isoOf (F : A ⟶ B) (ho : Function.Bijective F.obj)
    (v : ∀ a b, IsIso (viaHom F a b)) : A ≅ B :=
  let e := Equiv.ofBijective F.obj ho
  buildIso F e.symm e.symm_apply_apply e.apply_symm_apply v

lemma isIso_of (ho : Function.Bijective F.obj)
    (v : ∀ a b, IsIso (viaHom F a b)) : IsIso F :=
  inferInstanceAs (IsIso (isoOf F ho v).hom)

end Grassmann

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

variable {A B C D : DG.DGCat}
  {a a' a'' : A.Obj} {b b' b'' : B.Obj} {c c' : C.Obj}

namespace Grassmann

def tensorHom (x : GrassmannHom A a a') (y : GrassmannHom B b b') :
    GrassmannHom (A ⊗ B) (a, b) (a', b') := pair x y

@[fun_prop] lemma evenLinear_tensorHom_left (y : GrassmannHom B b b') :
    EvenLinear (fun x : GrassmannHom A a a' => tensorHom x y) :=
  evenLinear_pair_left y

@[fun_prop] lemma evenLinear_tensorHom_right (x : GrassmannHom A a a') :
    EvenLinear (fun y : GrassmannHom B b b' => tensorHom x y) :=
  evenLinear_pair_right x

@[simp] lemma transform_tensorHom (t : Symmetry) (x : GrassmannHom A a a')
    (y : GrassmannHom B b b') :
    transform t (tensorHom x y) = tensorHom (transform t x) (transform t y) :=
  transform_pair t x y

lemma ident_tensorHom : ident (A ⊗ B) (a, b) = tensorHom (ident A a) (ident B b) := by
  unfold ident tensorHom
  rw [pair_monomial (paritySign_invariant A.unit_deg) (paritySign_invariant B.unit_deg),
      wedgeSign_empty, one_smul,
    show (∅ : Support) ∆ ∅ = ∅ from bot_symmDiff _]
  rfl

@[simp] lemma mul_tensorHom (x : GrassmannHom A a a') (y : GrassmannHom B b b')
    (x' : GrassmannHom A a' a'') (y' : GrassmannHom B b' b'') :
    tensorHom x' y' ⋄ₛ tensorHom x y = tensorHom (x' ⋄ₛ x) (y' ⋄ₛ y) :=
  bi_tensor_pair (A.comp ..) (B.comp ..) x' y' x y

lemma via_tensorHom (F : A ⟶ C) (G : B ⟶ D)
    (x : GrassmannHom A a a') (y : GrassmannHom B b b') :
    via (F ⊗ₘ G) (tensorHom x y) = tensorHom (via F x) (via G y) :=
  map_tensorHom (viaHom F a a') (viaHom G b b') x y

lemma via_whiskerLeft (G : B ⟶ C)
    (x : GrassmannHom A a a') (y : GrassmannHom B b b') :
    via (A ◁ G) (tensorHom x y) = tensorHom x (via G y) :=
  map_whiskerLeft (viaHom G b b') x y

lemma via_whiskerRight (F : A ⟶ C)
    (x : GrassmannHom A a a') (y : GrassmannHom B b b') :
    via (F ▷ B) (tensorHom x y) = tensorHom (via F x) y :=
  map_whiskerRight (viaHom F a a') x y

lemma via_braiding (x : GrassmannHom A a a') (y : GrassmannHom B b b') :
    via (β_ A B).hom (tensorHom x y) = tensorHom y x :=
  map_braiding x y

lemma via_braiding_inv (x : GrassmannHom A a a') (y : GrassmannHom B b b') :
    via (β_ B A).inv (tensorHom x y) = tensorHom y x :=
  map_braiding x y

lemma via_associator (x : GrassmannHom A a a') (y : GrassmannHom B b b') (z : GrassmannHom C c c') :
    via (α_ A B C).hom (tensorHom (tensorHom x y) z) = tensorHom x (tensorHom y z) :=
  map_associator x y z

lemma via_associator_inv (x : GrassmannHom A a a') (y : GrassmannHom B b b')
    (z : GrassmannHom C c c') :
    via (α_ A B C).inv (tensorHom x (tensorHom y z)) = tensorHom (tensorHom x y) z :=
  map_associator_inv x y z

lemma via_leftUnitor (x : GrassmannHom A a a') :
    via (λ_ A).hom (tensorHom (ident (𝟙_ DG.DGCat) ()) x) = x :=
  map_leftUnitor x

lemma via_leftUnitor_inv (x : GrassmannHom A a a') :
    via (λ_ A).inv x = tensorHom (ident (𝟙_ DG.DGCat) ()) x :=
  map_leftUnitor_inv x

lemma via_rightUnitor (x : GrassmannHom A a a') :
    via (ρ_ A).hom (tensorHom x (ident (𝟙_ DG.DGCat) ())) = x :=
  map_rightUnitor x

lemma via_rightUnitor_inv (x : GrassmannHom A a a') :
    via (ρ_ A).inv x = tensorHom x (ident (𝟙_ DG.DGCat) ()) :=
  map_rightUnitor_inv x

variable {p q : (A ⊗ B).Obj}

lemma tensorHom_determining :
    Determining (fun x : GrassmannHom A p.1 q.1 × GrassmannHom B p.2 q.2 =>
      tensorHom x.1 x.2) :=
  pair_determining

lemma tensorHom_ext {X : Cochain} {f g : GrassmannHom (A ⊗ B) p q → Grassmann X}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ x y, f (tensorHom x y) = g (tensorHom x y)) (z) :
    f z = g z :=
  pair_ext hf hg h z

end Grassmann

namespace GrassmannArrow

def tensor (x : GrassmannArrow A) (y : GrassmannArrow B) : GrassmannArrow (A ⊗ B) :=
  ⟨_, _, Grassmann.tensorHom x.val y.val⟩

@[simp] lemma map_tensorHom (F : A ⟶ C) (G : B ⟶ D)
    (x : GrassmannArrow A) (y : GrassmannArrow B) :
    GrassmannArrow.map (F ⊗ₘ G) (GrassmannArrow.tensor x y) = GrassmannArrow.tensor
      (GrassmannArrow.map F x) (GrassmannArrow.map G y) :=
  congrArg (GrassmannArrow.mk _ _) (Grassmann.via_tensorHom F G x.val y.val)

@[simp] lemma map_whiskerLeft (G : B ⟶ C)
    (x : GrassmannArrow A) (y : GrassmannArrow B) :
    GrassmannArrow.map (A ◁ G) (GrassmannArrow.tensor x y) = GrassmannArrow.tensor x
      (GrassmannArrow.map G y) :=
  congrArg (GrassmannArrow.mk _ _) (Grassmann.via_whiskerLeft G x.val y.val)

@[simp] lemma map_whiskerRight (F : A ⟶ C)
    (x : GrassmannArrow A) (y : GrassmannArrow B) :
    GrassmannArrow.map (F ▷ B) (GrassmannArrow.tensor x y) = GrassmannArrow.tensor
      (GrassmannArrow.map F x) y :=
  congrArg (GrassmannArrow.mk _ _) (Grassmann.via_whiskerRight F x.val y.val)

@[simp] lemma map_braiding (x : GrassmannArrow A) (y : GrassmannArrow B) :
    GrassmannArrow.map (β_ A B).hom (GrassmannArrow.tensor x y) = GrassmannArrow.tensor y x :=
  congrArg (GrassmannArrow.mk _ _) (Grassmann.via_braiding x.val y.val)

@[simp] lemma map_braiding_inv (x : GrassmannArrow A) (y : GrassmannArrow B) :
    GrassmannArrow.map (β_ B A).inv (GrassmannArrow.tensor x y) = GrassmannArrow.tensor y x :=
  congrArg (GrassmannArrow.mk _ _) (Grassmann.via_braiding_inv x.val y.val)

@[simp] lemma map_associator (x : GrassmannArrow A) (y : GrassmannArrow B) (z : GrassmannArrow C) :
    GrassmannArrow.map (α_ A B C).hom (GrassmannArrow.tensor (GrassmannArrow.tensor x y) z) =
      GrassmannArrow.tensor x (GrassmannArrow.tensor y z) :=
  congrArg (GrassmannArrow.mk _ _) (Grassmann.via_associator x.val y.val z.val)

@[simp] lemma map_associator_inv (x : GrassmannArrow A) (y : GrassmannArrow B)
    (z : GrassmannArrow C) :
    GrassmannArrow.map (α_ A B C).inv (GrassmannArrow.tensor x (GrassmannArrow.tensor y z)) =
      GrassmannArrow.tensor (GrassmannArrow.tensor x y) z :=
  congrArg (GrassmannArrow.mk _ _) (Grassmann.via_associator_inv x.val y.val z.val)

@[simp] lemma map_leftUnitor (x : GrassmannArrow A) :
    GrassmannArrow.map (λ_ A).hom (GrassmannArrow.tensor (ident (𝟙_ DG.DGCat) ()) x) = x :=
  congrArg (GrassmannArrow.mk _ _) (Grassmann.via_leftUnitor x.val)

@[simp] lemma map_leftUnitor_inv (x : GrassmannArrow A) :
    GrassmannArrow.map (λ_ A).inv x = GrassmannArrow.tensor (ident (𝟙_ DG.DGCat) ()) x :=
  congrArg (GrassmannArrow.mk _ _) (Grassmann.via_leftUnitor_inv x.val)

@[simp] lemma map_rightUnitor (x : GrassmannArrow A) :
    GrassmannArrow.map (ρ_ A).hom (GrassmannArrow.tensor x (ident (𝟙_ DG.DGCat) ())) = x :=
  congrArg (GrassmannArrow.mk _ _) (Grassmann.via_rightUnitor x.val)

@[simp] lemma map_rightUnitor_inv (x : GrassmannArrow A) :
    GrassmannArrow.map (ρ_ A).inv x = GrassmannArrow.tensor x (ident (𝟙_ DG.DGCat) ()) :=
  congrArg (GrassmannArrow.mk _ _) (Grassmann.via_rightUnitor_inv x.val)

lemma tensor_ext {F G : A ⊗ B ⟶ C}
    (h : ∀ x y, GrassmannArrow.map F (GrassmannArrow.tensor x y) = GrassmannArrow.map G
        (GrassmannArrow.tensor x y)) :
    F = G := by
  apply hom_ext
  rintro ⟨p, q, z⟩
  exact determining_ext (Grassmann.tensorHom_determining (p := p) (q := q))
    (Grassmann.evenLinear_via F) (Grassmann.evenLinear_via G)
    (fun x => h ⟨_, _, x.1⟩ ⟨_, _, x.2⟩) z

end GrassmannArrow

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory

open _root_.OAI.CategoryTheory.DG.DGCat

variable {A B : DG.DGCat}

namespace Grassmann

def op {a b} (x : GrassmannHom A a b) : GrassmannHom (opp.obj A) b a := x

def unop {a b} (x : GrassmannHom (opp.obj A) a b) : GrassmannHom A b a := x

@[fun_prop] lemma evenLinear_op {a b} : EvenLinear (fun x : GrassmannHom A a b => op x) :=
  @EvenLinear.id (A.homComplex a b)

@[fun_prop] lemma evenLinear_unop {a b} :
    EvenLinear (fun x : GrassmannHom (opp.obj A) a b => unop x) :=
  @EvenLinear.id (A.homComplex b a)

@[simp] lemma transform_op {a b} (t : Symmetry) (x : GrassmannHom A a b) :
    transform t (op x) = op (transform t x) := rfl

@[simp] lemma transform_unop {a b} (t : Symmetry) (x : GrassmannHom (opp.obj A) a b) :
    transform t (unop x) = unop (transform t x) := rfl

@[simp] lemma op_unop {a b} (x : GrassmannHom (opp.obj A) a b) : op (unop x) = x := rfl

@[simp] lemma unop_op {a b} (x : GrassmannHom A a b) : unop (op x) = x := rfl

lemma op_bijective {a b} :
    Function.Bijective (op : GrassmannHom A a b → _) :=
  Function.bijective_id

@[simp] lemma op_ident {a} : op (ident A a) = ident (opp.obj A) a := rfl

@[simp] lemma unop_ident {a} : unop (ident (opp.obj A) a) = ident A a := rfl

@[simp] lemma op_mul {a b c} (y : GrassmannHom A b c) (x : GrassmannHom A a b) :
    op (y ⋄ₛ x) = op x ⋄ₛ op y :=
  (bi_transform (A.comp a b c) y x).symm

@[simp] lemma unop_mul {a b c} (y : GrassmannHom (opp.obj A) b c)
    (x : GrassmannHom (opp.obj A) a b) :
    unop (y ⋄ₛ x) = unop x ⋄ₛ unop y :=
  bi_transform (A.comp c b a) x y

lemma via_opp_op (F : A ⟶ B) {a b} (x : GrassmannHom A a b) :
    via (opp.map F) (op x) = op (via F x) := rfl

lemma via_oppSquare_inv {a b} (x : GrassmannHom (opp.obj (opp.obj A)) a b) :
    via (oppSquare.inv.app A) x = unop (unop x) :=
  map_id x

lemma via_oppTensor {a a' b b'} (x : GrassmannHom (opp.obj A) a a')
    (y : GrassmannHom (opp.obj B) b b') :
    via (Functor.LaxMonoidal.μ opp A B) (tensorHom x y) = op (tensorHom (unop x) (unop y)) :=
  map_id (tensorHom x y)

lemma via_oppTensor_inv {a a' b b'} (x : GrassmannHom A a a') (y : GrassmannHom B b b') :
    via (Functor.OplaxMonoidal.δ opp A B) (op (tensorHom x y)) = tensorHom (op x) (op y) :=
  map_id (op (tensorHom x y))

end Grassmann

namespace GrassmannArrow

def op (x : GrassmannArrow A) : GrassmannArrow (opp.obj A) := ⟨_, _, Grassmann.op x.val⟩

def unop (x : GrassmannArrow (opp.obj A)) : GrassmannArrow A := ⟨_, _, Grassmann.unop x.val⟩

@[simp] lemma unop_map_opp (F : A ⟶ B) (x : GrassmannArrow (opp.obj A)) :
    unop (GrassmannArrow.map (opp.map F) x) = GrassmannArrow.map F (unop x) := rfl

@[simp] lemma map_oppTensor (x : GrassmannArrow (opp.obj A)) (y : GrassmannArrow (opp.obj B)) :
    GrassmannArrow.map (Functor.LaxMonoidal.μ opp A B) (tensor x y) =
      op (tensor (unop x) (unop y)) :=
  congrArg (GrassmannArrow.mk _ _) (Grassmann.via_oppTensor x.val y.val)

end GrassmannArrow

end

end OAI.CategoryTheory.DG
