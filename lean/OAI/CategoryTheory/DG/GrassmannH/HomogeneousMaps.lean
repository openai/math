import OAI.CategoryTheory.DG.Grassmann.Composition
import OAI.CategoryTheory.DG.GrassmannH.Basic

/-!
Monomials encode homogeneous cohomology classes in the envelope, including the grading shifts of
maps and pairings.
-/

namespace OAI.CategoryTheory

noncomputable section

open _root_.CategoryTheory BigradedDG OAI.Algebra.BigradedComplex
open scoped symmDiff BigradedDG.Morita

open DG

abbrev BigradedDG.Morita.IndexedCategory.grassmannHom {I : Type} (A : Morita.IndexedCategory I)
    (i j) :=
  GrassmannH (A.homComplex i j)

abbrev BigradedDG.Morita.Bimodule.grassmannH {I J : Type} {A : Morita.IndexedCategory I}
    {B : Morita.IndexedCategory J} (P : Morita.Bimodule A B) (i j) :=
  GrassmannH (P.c i j)

namespace DG

abbrev GrassmannHomH (A : DG.DGCat) :=
  Morita.IndexedCategory.grassmannHom (Morita.IndexedCategory.ofCategory A)

namespace GrassmannH

open Grassmann
variable {X Y Z U V W : Cochain}

def IsPure (r : Degree) (x : GrassmannH X) : Prop :=
  Morita.Homogeneous r (coeff ∅ x) ∧ ∀ s, s ≠ ∅ → coeff s x = 0

def pure : Morita.Cohomology X → GrassmannH X := monomial ∅

variable {r s : Degree}

lemma IsPure.rest {x : GrassmannH X} (h : IsPure r x) :
    GrassmannH.pure (coeff ∅ x) = x := by
  apply Grassmann.ext
  intro a
  rw [GrassmannH.pure, coeff_monomial]
  split
  · next ha =>
      subst a
      exact parityProj_eq (coeff_spec ..)
  · next ha => exact (h.2 _ (Ne.symm ha)).symm

lemma pure_spec {x : Morita.Cohomology X} (h : Morita.Homogeneous r x) :
    IsPure r (GrassmannH.pure x) := by
  constructor
  · rw [GrassmannH.pure, coeff_monomial, ite_eq_left rfl, parityProj_apply, X.coh.parity_G h]
    exact Morita.Homogeneous.smul _ (h.add (Morita.Homogeneous.smul _
          (Morita.Homogeneous.smul _ h)))
  · intro a ha; rw [GrassmannH.pure, coeff_monomial, ite_eq_right (Ne.symm ha)]

lemma coeff_pure_zero {x : Morita.Cohomology X} (h : Morita.Homogeneous 0 x) :
    coeff ∅ (GrassmannH.pure x) = x :=
  coeff_same (paritySign_invariant h)

lemma map_pure (f : Morita.CohomologyMap X Y) (x : Morita.Cohomology X) :
    GrassmannH.map f (GrassmannH.pure x) = GrassmannH.pure (f x) :=
  GrassmannH.map_monomial ..

lemma IsPure.map {x : GrassmannH X} (hx : IsPure r x) (f : Morita.CohomologyMap X Y) :
    IsPure r (GrassmannH.map f x) := by
  rw [← hx.rest, map_pure]
  exact pure_spec (f.map_degree hx.1)

lemma IsPure.arrow {x : GrassmannH X} (hx : IsPure r x) (f : X ⟶ Y) : IsPure r (arrow f x) :=
  hx.map _

lemma post_bi (p : Pairing X Y Z) (x y) : post p x y = Grassmann.bi p.H x y := by
  induction x using Grassmann.induction with
  | add => rw [(evenLinear_post_left ..).add, (evenLinear_bi_left ..).add]; congr 1
  | gen s x hx =>
    induction y using Grassmann.induction with
    | add => rw [(evenLinear_post_right ..).add, (evenLinear_bi_right ..).add]; congr 1
    | gen => rw [post_monomial,bi_monomial] <;> assumption

lemma post_monomial_empty (p : Pairing X Y Z) {x : Morita.Cohomology X} {y : Morita.Cohomology Y}
    {t : Support}
    (hx : X.coh.parity x = Grassmann.paritySign ∅ • x)
    (hy : Y.coh.parity y = Grassmann.paritySign t • y) :
    post p (GrassmannH.pure x) (monomial t y) = monomial t (p.H.e x y) := by
  rw [GrassmannH.pure, post_monomial p hx hy, wedgeSign_empty, one_smul, show ∅ ∆ t =
      t from bot_symmDiff _]

lemma post_monomial_empty' (p : Pairing X Y Z) {x : Morita.Cohomology X} {y : Morita.Cohomology Y}
    {t : Support}
    (hx : X.coh.parity x = Grassmann.paritySign t • x)
    (hy : Y.coh.parity y = Grassmann.paritySign ∅ • y) :
    post p (monomial t x) (GrassmannH.pure y) = monomial t (p.H.e x y) := by
  rw [GrassmannH.pure, post_monomial p hx hy, wedgeSign_empty_right, one_smul, show t ∆ ∅ =
      t from symmDiff_bot _]

lemma IsPure.post {x : GrassmannH X} {y : GrassmannH Y} (hx : IsPure r x) (hy : IsPure s y)
    (p : Pairing X Y Z) : IsPure (r+s) (post p x y) := by
  rw [← hx.rest, ← hy.rest]
  rw [show GrassmannH.pure (coeff ∅ y) = monomial ∅ (coeff ∅ y) from rfl,
      post_monomial_empty p (coeff_spec ..) (coeff_spec ..)]
  exact pure_spec (p.H.deg hx.1 hy.1)

lemma post_pure_left (p : Pairing X Y Z) {x : Morita.Cohomology X} (hx : Morita.Homogeneous 0 x)
    (y : GrassmannH Y) :
    post p (GrassmannH.pure x) y = GrassmannH.map (.atLeft p hx) y := by
  induction y using Grassmann.induction with
  | add => rw [(evenLinear_post_right ..).add,(GrassmannH.evenLinear_map ..).add]; congr 1
  | gen s y hy => rw [post_monomial_empty p (paritySign_invariant hx) hy, GrassmannH.map_monomial]; rfl

lemma post_pure_right (p : Pairing X Y Z) (x : GrassmannH X) {y : Morita.Cohomology Y}
    (hy : Morita.Homogeneous 0 y) :
    post p x (GrassmannH.pure y) = GrassmannH.map (.atRight p hy) x := by
  induction x using Grassmann.induction with
  | add => rw [(evenLinear_post_left ..).add,(GrassmannH.evenLinear_map ..).add]; congr 1
  | gen s x hx => rw [post_monomial_empty' p hx (paritySign_invariant hy), GrassmannH.map_monomial]; rfl

lemma post_three {p : Pairing X Y U} {q : Pairing U Z W} {r : Pairing Y Z V} {s : Pairing X V W}
    (h : ∀ x y z, q.H.e (p.H.e x y) z = s.H.e x (r.H.e y z)) (x y z) :
    post q (post p x y) z = post s x (post r y z) := by
  simp only [post_bi]
  exact (Grassmann.assoc_iff ..).mpr h x y z

lemma post_nat {p : Pairing X Y Z} {q : Pairing U V W}
    {f : Morita.CohomologyMap X U} {g : Morita.CohomologyMap Y V} {k : Morita.CohomologyMap Z W}
    (h : ∀ x y, k (p.H.e x y) = q.H.e (f x) (g y)) (x y) :
    GrassmannH.map k (post p x y) = post q (GrassmannH.map f x) (GrassmannH.map g y) := by
  simp only [post_bi]
  exact (Grassmann.pair_naturality_iff ..).mpr h x y

lemma post_nat_left {p : Pairing X Y Z} {q : Pairing U Y W}
    {f : Morita.CohomologyMap X U} {k : Morita.CohomologyMap Z W}
    (h : ∀ x y, k (p.H.e x y) = q.H.e (f x) y) (x y) :
    GrassmannH.map k (post p x y) = post q (GrassmannH.map f x) y := by
  rw [post_nat (q := q) (f := f) (g := .id _) h x y, GrassmannH.map_id]

lemma post_nat_right {p : Pairing X Y Z} {q : Pairing X V W}
    {g : Morita.CohomologyMap Y V} {k : Morita.CohomologyMap Z W}
    (h : ∀ x y, k (p.H.e x y) = q.H.e x (g y)) (x y) :
    GrassmannH.map k (post p x y) = post q x (GrassmannH.map g y) := by
  rw [post_nat (q := q) (g := g) (f := .id _) h x y, GrassmannH.map_id]

lemma post_change {p : Pairing X Y Z} {q : Pairing X Y W} {f : Morita.CohomologyMap Z W}
    (h : ∀ x y, f (p.H.e x y) = q.H.e x y) (x y) :
    GrassmannH.map f (post p x y) = post q x y := by
  rw [post_nat_right (q := q) (g := .id _) h x y, GrassmannH.map_id]

lemma Represents.bi {x : Grassmann X} {a : GrassmannH X} {y : Grassmann Y} {b : GrassmannH Y}
    (hx : Represents x a) (hy : Represents y b) (p : Pairing X Y Z) :
    Represents (Grassmann.bi p x y) (post p a b) :=
  (hx.pair hy).map _

lemma post_transform (p : Pairing X Y Z) (x y) :
    post p.braided y x = post p x y := by
  apply ((represents_rep y).bi (represents_rep x) _).unique
  rw [bi_transform]
  exact (represents_rep x).bi (represents_rep y) _

lemma post_product (x : GrassmannH X) (y : GrassmannH Y) :
    post (product X Y) x y = GrassmannH.pair x y := by
  apply ((represents_rep x).bi (represents_rep y) _).unique
  rw [bi_product]; exact (represents_rep x).pair (represents_rep y)

lemma post_tensor (p : Pairing X U Z) (q : Pairing Y V W) (x y u v) :
    post (Tensor.pair p q) (GrassmannH.pair x y) (GrassmannH.pair u v) =
      GrassmannH.pair (post p x u) (post q y v) := by
  apply (((represents_rep x).pair (represents_rep y)).bi ((represents_rep u).pair
        (represents_rep v)) _).unique
  rw [bi_tensor_pair]
  exact ((represents_rep x).bi (represents_rep u) _).pair ((represents_rep y).bi
      (represents_rep v) _)

lemma IsPure.pair {x : GrassmannH X} {y : GrassmannH Y} (hx : IsPure r x) (hy : IsPure s y) :
    IsPure (r+s) (GrassmannH.pair x y) := by rw [← post_product]; exact hx.post hy _

/-! ## Categories -/

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

section
variable {i j k l : I}

def one (A : Morita.IndexedCategory I) (i : I) : A.grassmannHom i i := GrassmannH.pure (A.one i)

def mul (y : A.grassmannHom j k) (x : A.grassmannHom i j) : A.grassmannHom i k :=
  post (A.compPair i j k) y x

scoped infixr:70 " ⋄ₕ " => GrassmannH.mul

lemma one_pure (i : I) : IsPure 0 (one A i) := pure_spec (A.one_degree i)

lemma IsPure.mul {x : A.grassmannHom j k} {y : A.grassmannHom i j} (hx : IsPure r x)
    (hy : IsPure s y) :
    IsPure (r+s) (x ⋄ₕ y) :=
  hx.post hy _

lemma represents_one (A : Morita.IndexedCategory I) (i) :
    Represents (Grassmann.ident A.toCategory i) (one A i) :=
  represents_monomial (paritySign_invariant (A.id_degree _)) (paritySign_invariant (A.one_degree _))
    ⟨_, rfl⟩

lemma Represents.mul {x : GrassmannHom A.toCategory j k} {a : A.grassmannHom j k}
    {y : GrassmannHom A.toCategory i j} {b : A.grassmannHom i j}
    (hx : Represents x a) (hy : Represents y b) :
    Represents (x ⋄ₛ y) (a ⋄ₕ b) :=
  hx.bi hy _

lemma mul_assoc (x : A.grassmannHom k l) (y : A.grassmannHom j k) (z : A.grassmannHom i j) :
    (x ⋄ₕ y) ⋄ₕ z = x ⋄ₕ y ⋄ₕ z := post_three Morita.cohomComp_assoc x y z

lemma one_mul (x : A.grassmannHom i j) : one A j ⋄ₕ x = x := by
  rw [GrassmannH.mul, post_bi]; exact ((left_unit_iff _ (A.one_degree _)).mpr Morita.id_cohomComp) x

lemma mul_one (x : A.grassmannHom i j) : x ⋄ₕ one A i = x := by
  rw [GrassmannH.mul, post_bi]; exact ((right_unit_iff _ (A.one_degree _)).mpr Morita.cohomComp_id) x

lemma op_mul (x : A.grassmannHom j k) (y : A.grassmannHom i j) :
    GrassmannH.mul (A := A.op) y x = x ⋄ₕ y :=
  post_transform (A.compPair ..) _ _

end

lemma mul_pair {i j k : I} {u v w : J}
    (x : A.grassmannHom j k) (y : B.grassmannHom v w) (a : A.grassmannHom i j)
      (b : B.grassmannHom u v) :
    GrassmannH.mul (A := A ⊠ B) (i := (i, u)) (j := (j, v)) (k := (k, w)) (GrassmannH.pair x y)
      (GrassmannH.pair a b) =
      GrassmannH.pair (x ⋄ₕ a) (y ⋄ₕ b) :=
  post_tensor (A.compPair ..) (B.compPair ..) _ _ _ _

lemma pair_one (i : I) (j : J) :
    GrassmannH.pair (one A i) (one B j) = one (A ⊠ B) (i, j) := by
  apply ((represents_one A i).pair (represents_one B j)).unique
  erw [Grassmann.ident, Grassmann.ident, Grassmann.pair_monomial (paritySign_invariant
        (A.id_degree _)) (paritySign_invariant (B.id_degree _)),
    wedgeSign_empty, one_smul, show (∅ : Support) ∆ ∅ = ∅ from bot_symmDiff _]
  exact represents_one (A ⊠ B) (i, j)

section DGC
variable {S T R : DG.DGCat} {a b c : S.Obj}

abbrev ident (S : DG.DGCat) (a) : GrassmannHomH S a a := one (Morita.IndexedCategory.ofCategory S) a

def via (f : S ⟶ T) (x : GrassmannHomH S a b) : GrassmannHomH T (f.obj a) (f.obj b) :=
  arrow (viaHom f a b) x

lemma Represents.via {x : GrassmannHom S a b} {z : GrassmannHomH S a b} (h : Represents x z)
    (f : S ⟶ T) :
    Represents (Grassmann.via f x) (GrassmannH.via f z) :=
  h.map _

lemma IsPure.via {x : GrassmannHomH S a b} (h : IsPure r x) (f : S ⟶ T) :
    IsPure r (GrassmannH.via f x) := h.arrow _

lemma via_ident (f : S ⟶ T) (a) :
    GrassmannH.via f (GrassmannH.ident S a) = GrassmannH.ident T (f.obj a) := by
  apply ((represents_one (Morita.IndexedCategory.ofCategory S) a).via f).unique
  rw [Grassmann.via_ident]; exact represents_one (Morita.IndexedCategory.ofCategory T) _

lemma via_mul (f : S ⟶ T) (y : GrassmannHomH S b c) (x : GrassmannHomH S a b) :
    GrassmannH.via f (y ⋄ₕ x) = GrassmannH.via f y ⋄ₕ GrassmannH.via f x := by
  apply (((represents_rep y).mul (A := Morita.IndexedCategory.ofCategory S) (represents_rep x)).via
      f).unique
  rw [Grassmann.via_mul]
  exact ((represents_rep y).via f).mul (A := Morita.IndexedCategory.ofCategory T)
    ((represents_rep x).via f)

lemma via_id (x : GrassmannHomH S a b) : GrassmannH.via (𝟙 S) x = x := arrow_id x

lemma via_comp (f : S ⟶ T) (g : T ⟶ R) (x : GrassmannHomH S a b) :
    GrassmannH.via (f ≫ g) x = GrassmannH.via g (GrassmannH.via f x) :=
  arrow_comp _ _ x

end DGC

/-! ## Bimodules and entrances -/
variable {P P' : Morita.Bimodule A B} {Q Q' : Morita.Bimodule B C}
  {i i' i'' : I} {j j' j'' : J} {k k' : K}

def leftAct (x : A.grassmannHom i i') (y : P.grassmannH i j) : P.grassmannH i' j :=
  post (P.pairLeft ..) x y

def rightAct (x : P.grassmannH i j) (y : B.grassmannHom j' j) : P.grassmannH i j' :=
  post (P.pairRight ..) x y

def barPair (x : P.grassmannH i j) (y : Q.grassmannH j k) : (P ⊚ Q).grassmannH i k :=
  post (P.insertPair Q i j k) x y

scoped infixr:70 " ▷ₕ " => leftAct
scoped infixr:70 " ◁ₕ " => rightAct
scoped infixr:70 " ⋈ₕ " => barPair

lemma IsPure.barPair {x : P.grassmannH i j} {y : Q.grassmannH j k} (hx : IsPure r x)
    (hy : IsPure s y) :
    IsPure (r+s) (x ⋈ₕ y) := hx.post hy _

lemma one_leftAct (x : P.grassmannH i j) : one A i ▷ₕ x = x := by
  rw [leftAct, post_bi]; exact (left_unit_iff _ (A.one_degree _)).mpr Morita.one_leftAction x

lemma rightAct_one (x : P.grassmannH i j) : x ◁ₕ one B j = x := by
  rw [rightAct, post_bi]; exact (right_unit_iff _ (B.one_degree _)).mpr Morita.rightAction_one x

lemma barPair_balance (x : P.grassmannH i j) (y : B.grassmannHom j' j) (z : Q.grassmannH j' k) :
    (x ◁ₕ y) ⋈ₕ z = x ⋈ₕ y ▷ₕ z :=
  post_three Morita.barPairing_balance x y z

lemma barPair_rightAct (x : P.grassmannH i j) (y : Q.grassmannH j k) (z : C.grassmannHom k' k) :
    (x ⋈ₕ y) ◁ₕ z = x ⋈ₕ y ◁ₕ z :=
  post_three Morita.barPairing_rightAction x y z

lemma barPair_leftAct (x : A.grassmannHom i i') (y : P.grassmannH i j) (z : Q.grassmannH j k) :
    x ▷ₕ y ⋈ₕ z = (x ▷ₕ y) ⋈ₕ z := by
  symm; exact post_three (fun _ _ _ => (Morita.barPairing_leftAction ..).symm) x y z

end GrassmannH

end DG

/-! ## Arrow bridge -/

open DG.GrassmannH

namespace BigradedDG.Morita.QuasiFunctor

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
    {f : I → J} {g : J → K}
    (F : QuasiFunctor A B f)
    {i i' i'' : I} {j : J} {k : K}

def grassmannMark (i : I) : F.bimodule.grassmannH i (f i) := GrassmannH.pure (F.mark i)

def grassmannH (x : A.grassmannHom i i') : B.grassmannHom (f i) (f i') :=
  GrassmannH.map F.mapCohomology x

lemma grassmannMark_plain (i) : IsPure 0 (F.grassmannMark i) := pure_spec (F.degree_mark i)

lemma grassmannMark_column (x : B.grassmannHom j (f i)) :
    F.grassmannMark i ◁ₕ x = GrassmannH.map (F.column i j) x := post_pure_left _ (F.degree_mark i) x

lemma grassmannMark_barPairing {Q : Morita.Bimodule B C} (x : Q.grassmannH (f i) k) :
    F.grassmannMark i ⋈ₕ x = GrassmannH.map (F.pull Q) x :=
  post_pure_left _ (F.degree_mark i) x

lemma grassmannMark_pull (Q : Morita.Bimodule B C) (i : I) (k : K) :
    Function.Bijective (fun x : Q.grassmannH (f i) k => F.grassmannMark i ⋈ₕ x) := by
  simp_rw [grassmannMark_barPairing]
  exact (GrassmannH.map_bij _).mpr (F.pull_bij Q i k)

lemma grassmannMark_lift (x : A.grassmannHom i i') :
    F.grassmannMark i' ◁ₕ F.grassmannH x = x ▷ₕ F.grassmannMark i := by
  rw [grassmannMark_column, grassmannMark, leftAct, post_pure_right _ _ (F.degree_mark i)]
  exact Grassmann.ext fun s => F.lift_mark (Grassmann.coeff s x)

lemma compose_grassmannMark (G : QuasiFunctor B C g) (i : I) :
    (F.compose G).grassmannMark i = F.grassmannMark i ⋈ₕ G.grassmannMark (f i) := by
  rw [grassmannMark_barPairing, grassmannMark, grassmannMark, map_pure]; rfl

end BigradedDG.Morita.QuasiFunctor

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

variable {X Y Z : Cochain} {n m : ℤ}

structure ShiftedHomologyMap (X Y : Cochain)
    (cost : ℤ) extends Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y where
  gr : ∀ ⦃g x⦄, Morita.Homogeneous g x → Morita.Homogeneous (g - (0, cost)) (toLinearMap x)

namespace ShiftedHomologyMap
open Function

instance : FunLike (ShiftedHomologyMap X Y n) (Morita.Cohomology X) (Morita.Cohomology Y) where
  coe f := f.toLinearMap
  coe_injective := by rintro ⟨f,p⟩ ⟨g,q⟩ e; cases DFunLike.coe_injective e; rfl

instance :
    LinearMapClass (ShiftedHomologyMap X Y n) ℂ (Morita.Cohomology X) (Morita.Cohomology Y) where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

variable (f : ShiftedHomologyMap X Y n)

def shiftTarget : Morita.CohomologyMap X (Morita.quantumShift n Y) :=
  ⟨f.toLinearMap, f.gr⟩

def unshiftTarget (k : Morita.CohomologyMap X (Morita.quantumShift n Y)) :
    ShiftedHomologyMap X Y n :=
  ⟨k.toLinearMap, k.graded⟩

open GrassmannH

def grassmann (x : GrassmannH X) : GrassmannH Y :=
  unshift n (map f.shiftTarget x)

lemma coeff_grassmann (s) (x : GrassmannH X) :
    Grassmann.coeff s (f.grassmann x) = f (Grassmann.coeff s x) := rfl

lemma grassmann_monomial (s) (x : Morita.Cohomology X) :
    f.grassmann (Grassmann.monomial s x) = Grassmann.monomial s (f x) := by
  rw [grassmann, map_monomial, unshift_monomial]
  rfl

lemma grassmann_bij : Bijective f.grassmann ↔ Bijective f :=
  ((unshift_bijective n).of_comp_iff' (map f.shiftTarget)).trans (map_bij f.shiftTarget)

def pre (a : Morita.CohomologyMap Z X) : ShiftedHomologyMap Z Y n :=
  unshiftTarget (f.shiftTarget.comp a)

def post (a : Morita.CohomologyMap Y Z) : ShiftedHomologyMap X Z n :=
  ⟨a.toLinearMap.comp f.toLinearMap, fun _ _ h => a.map_degree (f.gr h)⟩

lemma grassmann_pre (a : Morita.CohomologyMap Z X) (x : GrassmannH Z) :
    (f.pre a).grassmann x = f.grassmann (map a x) := by
  apply Grassmann.ext
  intro s
  simp only [coeff_grassmann, coeff_map]
  rfl

lemma grassmann_post (a : Morita.CohomologyMap Y Z) (x : GrassmannH X) :
    (f.post a).grassmann x = map a (f.grassmann x) := by
  apply Grassmann.ext
  intro s
  simp only [coeff_grassmann, coeff_map]
  rfl

def toHMap (f : ShiftedHomologyMap X Y 0) : Morita.CohomologyMap X Y :=
  ⟨f.toLinearMap, fun i _ h =>
    (sub_zero i) ▸ (show Morita.Homogeneous (i - 0) _ from f.gr h)⟩

lemma grassmann_toHMap (f : ShiftedHomologyMap X Y 0) (x) :
    map f.toHMap x = f.grassmann x := by
  apply Grassmann.ext
  intro s
  simp only [coeff_grassmann, coeff_map]
  rfl

end ShiftedHomologyMap

namespace GrassmannH
open Grassmann
open scoped symmDiff

structure IsMonomial (s : Support) (z : GrassmannH X) (x : Morita.Cohomology X) : Prop where
  parity : X.coh.parity x = Grassmann.paritySign s • x
  monomial : z = Grassmann.monomial s x

variable {s t : Support} {z : GrassmannH X} {x : Morita.Cohomology X}

lemma IsMonomial.coeff (h : IsMonomial s z x) : Grassmann.coeff s z = x := by
  rw [h.monomial, coeff_same h.parity]

lemma IsMonomial.monomial_eq {w : GrassmannH X} {y : Morita.Cohomology X} (h : IsMonomial s z x)
    (k : IsMonomial s w y) (e : z = w) :
    x = y := by rw [← h.coeff, ← k.coeff, e]

lemma monomial_gr {i} (h : Morita.Homogeneous i x) (e : sign ℂ i = Grassmann.paritySign s) :
    IsMonomial s (monomial s x) x :=
  ⟨matchesParity h e, rfl⟩

lemma monomial_pure (h : Morita.Homogeneous 0 x) : IsMonomial ∅ (GrassmannH.pure x) x :=
  ⟨paritySign_invariant h, rfl⟩

lemma IsMonomial.map (h : IsMonomial s z x) (f : Morita.CohomologyMap X Y) :
    IsMonomial s (GrassmannH.map f z) (f x) :=
  ⟨paritySign_map (on f) h.parity, by rw [h.monomial, GrassmannH.map_monomial]⟩

lemma IsMonomial.shift (h : IsMonomial s z x) (n : ℤ) :
    IsMonomial s (GrassmannH.shift n z) (show Morita.Cohomology (Morita.quantumShift n X) from x) :=
  ⟨(shiftQ_parity n x).trans h.parity, by rw [h.monomial, GrassmannH.shift_monomial]⟩

variable {w : GrassmannH Y} {y : Morita.Cohomology Y}

lemma IsMonomial.signed (h : IsMonomial s z x) (k : IsMonomial t w y) (p : Pairing X Y Z) :
    IsMonomial (s ∆ t) (post p z w) (wedgeSign s t • p.H.e x y) := by
  constructor
  · rw [_root_.map_smul, Pairing.parity_e, h.parity, k.parity, paritySign_symmDiff]
    rw [_root_.map_smul, _root_.map_smul, LinearMap.smul_apply]
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  · rw [h.monomial, k.monomial, post_monomial p h.parity k.parity, _root_.map_smul]

lemma IsMonomial.post (h : IsMonomial s z x) (k : IsMonomial t w y) (e : wedgeSign s t = 1)
    (p : Pairing X Y Z) :
    IsMonomial (s ∆ t) (post p z w) (p.H.e x y) := by
  have a := h.signed k p
  rwa [e, one_smul] at a

lemma IsMonomial.post₂ (h : IsMonomial ∅ z x) (k : IsMonomial s w y) (p : Pairing X Y Z) :
    IsMonomial s (GrassmannH.post p z w) (p.H.e x y) := by
  have a := h.post k (wedgeSign_empty _) p
  rwa [show ∅ ∆ s = s from bot_symmDiff _] at a

private lemma wedgeSign_cases (dis : Disjoint s t) :
    wedgeSign s t = 1 ∨ wedgeSign s t = -1 := by
  unfold wedgeSign
  rw [ite_eq_left dis]
  suffices ∀ n : ℕ, (-1 : ℂ)^n = 1 ∨ (-1 : ℂ)^n = -1 from this _

  intro n
  rcases Nat.even_or_odd n with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

lemma exists_compatible_supports (i j : Degree) :
    ∃ s t, sign ℂ i = Grassmann.paritySign s ∧ sign ℂ j = Grassmann.paritySign t ∧ wedgeSign s t =
      1 := by
  have hi : sign ℂ i = 1 ∨ sign ℂ i = -1 := eps_cases _
  have hj : sign ℂ j = 1 ∨ sign ℂ j = -1 := eps_cases _
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact ⟨∅,∅, by simp [hi, hj]⟩
  · exact ⟨∅, {0}, by simp [hi, hj]⟩
  · exact ⟨{0},∅, by simp [hi, hj]⟩
  · rcases wedgeSign_cases (s := {0}) (t := {1}) (by simp) with h|h
    · exact ⟨{0}, {1}, by simp [hi, hj, h]⟩
    · have g : wedgeSign {1} {0} = 1 := by
        rw [wedgeSign_odd (paritySign_singleton 1), paritySign_singleton, h]; simp
      exact ⟨{1}, {0}, by simp [hi, hj, g]⟩

lemma monomial_exists {i} (hx : Morita.Homogeneous i x) :
    ∃ s z, IsMonomial s z x := by
  obtain ⟨s, _, hi, -⟩ := exists_compatible_supports i 0
  exact ⟨s, _, monomial_gr hx hi⟩

lemma wedgeSign_monomial {i j} (hx : Morita.Homogeneous i x) (hy : Morita.Homogeneous j y) :
    ∃ s t z w, IsMonomial s z x ∧ IsMonomial t w y ∧ wedgeSign s t = 1 ∧ wedgeSign t s =
      koszulSign i j := by
  obtain ⟨s, t, hi, hj, h⟩ := exists_compatible_supports i j
  exact ⟨s, t, _, _, monomial_gr hx hi, monomial_gr hy hj,
      h, by rw [wedgeSign_cross hj hi, h, _root_.one_mul, koszulSign_comm]⟩

end GrassmannH

end

end OAI.CategoryTheory.DG
