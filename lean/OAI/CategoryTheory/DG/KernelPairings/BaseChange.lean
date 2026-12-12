import OAI.CategoryTheory.BigradedDG.Morita.CompositionEquivalence
import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.CategoryTheory.DG.SegalKernel.Restriction

/-!
Restriction along Morita equivalences and external products preserve pairings that present derived
kernel composites.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

open BicategoryData
local notation:max "★" f:arg => MoritaObj.Restriction.funOf f

variable {A B C A' B' C' : DG.DGCat}

namespace MoritaObj
open Restriction

variable {F : A ⟶ A'} {G : B ⟶ B'}

lemma pull_equivalence (hf : DGCat.MoritaEquivalence F) (hg : DGCat.MoritaEquivalence G) :
    (Morita.Bimodule.pull_derives ★F ★G).lift.IsEquivalence := by
  have ho : DGCat.MoritaEquivalence (DGCat.opp.map G) :=
    ⟨fun i j => hg.1 j i, (DGCat.splitGenerates_opp G).mpr hg.2⟩
  have hp : DGCat.MoritaEquivalence (Kernel.Restriction.onPair F G) :=
    ⟨hf.1.tensor ho.1, hf.2.tensor ho.2⟩
  have : (DGModule.homotopical_pull (Kernel.Restriction.onPair F G)).lift.IsEquivalence :=
    hp.equivalence
  have := Functor.isEquivalence_of_iso (Kernel.Restriction.derivedRestrictIso F G)
  exact Functor.isEquivalence_of_comp_left (Kernel.derivedEquivalence A' B').functor _

lemma res_equivalence (hf : DGCat.MoritaEquivalence F) (hg : DGCat.MoritaEquivalence G) :
    (restrictions.res F G).IsEquivalence :=
  pull_equivalence hf hg

lemma unit_weakEq (hf : DGCat.QuasiFullyFaithful F) : WeakEq (unit ★F) :=
  fun i j => hf j i

lemma strongAt (hf : DGCat.MoritaEquivalence F) :
    restrictions.lax.StrongAt (verticalArrow (V := fun A B : DG.DGCat => A ⟶ B) F) := by
  refine restrictions.strongAt_of_reflect F (unit_weakEq hf.1).isIso (fun k => ?_)
  have := res_equivalence hf (show DGCat.MoritaEquivalence (restrictions.id k) from WeakEq.id k)
  infer_instance

lemma weakEq_of_iso {P Q : bimodules A B} (f : P ⟶ Q) (h : IsIso (ho f)) : WeakEq f := by
  intro i j
  apply (quasi_iff_total _).mpr
  change Function.Bijective (f.mapCohomology (i := i) (j := j))
  rw [← funext (DerivedHom.fiberH_ho f)]
  exact DerivedHom.fiberH_bijective (ho f) i j

lemma cmp_weakEq (F : A ⟶ A') (H : C ⟶ C') (hg : DGCat.MoritaEquivalence G)
    (P : bimodules A' B') (Q : bimodules B' C') :
    WeakEq (cmp ★F ★G ★H P Q) :=
  weakEq_of_iso _ ((strongAt hg).cmp (i := verticalArrow F) (k := verticalArrow H) (Ho.of P)
      (Ho.of Q))

end MoritaObj

namespace KernelPairings

open Kernel Grassmann
open Kernel.Restriction (restrictIso)

variable {P : Kernel A B} {Q : Kernel B C} {R : Kernel A C}
  {P' : Kernel A' B'} {Q' : Kernel B' C'} {R' : Kernel A' C'}
  {F : A ⟶ A'} {G : B ⟶ B'} {H : C ⟶ C'}

/-- Over-map as a map of matrices. -/
def project (f : Over F G P P') :
    P.bimodule ⟶ P'.bimodule.res ★F ★G :=
  bimoduleMap f.hom ≫ (restrictIso F G P').hom

lemma project_weakEq (f : Over F G P P') : WeakEq (project f) ↔ WeakEq f.hom :=
  ⟨fun w ab => w ab.1 ab.2, fun w a b => w (a, b)⟩

namespace BalancedPairing

/-- Reading on bars. -/
def barMap (s : KernelPairings.BalancedPairing P Q R) : P.bimodule ⊚ Q.bimodule ⟶ R.bimodule :=
  Kernel.augment P Q ≫ bimoduleMap s.fold

lemma mapFiber_barMap (s : KernelPairings.BalancedPairing P Q R) (a b c)
    (p : Grassmann.BimoduleFiber P.bimodule a b) (q : Grassmann.BimoduleFiber Q.bimodule b c) :
    mapFiber s.barMap a c (barPair p q) = (s.fiberPairing a b c).op p q := by
  rw [barMap, mapFiber_comp, mapFiber_augment]
  exact s.send_fold a b c p q

lemma vanishesOnPositiveBars (s : KernelPairings.BalancedPairing P Q R) :
    VanishesOnPositiveBars s.barMap :=
  (vanishesOnPositiveBars_augment ..).comp _

def IsDerivedPairing (s : KernelPairings.BalancedPairing P Q R) : Prop := WeakEq s.barMap

lemma barMap_universal (P : Kernel A B) (Q : Kernel B C) :
    (universal P Q).barMap = Kernel.augment P Q := by
  apply (vanishesOnPositiveBars _).ext (vanishesOnPositiveBars_augment P Q)
  intro a b c p q
  rw [BalancedPairing.mapFiber_barMap, mapFiber_augment]
  rfl

lemma isDerivedPairing_universal (h : P.FlatFirst) (Q : Kernel B C) :
    (universal P Q).IsDerivedPairing := by
  rw [IsDerivedPairing, barMap_universal]
  exact h.augment_weakEq Q

open MoritaObj.Restriction

variable {s : KernelPairings.BalancedPairing P Q R} {t : KernelPairings.BalancedPairing P' Q' R'}
  {f : Over F G P P'} {g : Over G H Q Q'} {h : Over F H R R'}

lemma Intertwines.bar (e : s.Intertwines t f g h) :
    s.barMap ≫ project h =
      Morita.Bimodule.barMap (project f) (project g) ≫
        MoritaObj.Restriction.cmp ★F ★G ★H P'.bimodule Q'.bimodule ≫
          (t.barMap.res ★F ★H).asHom := by
  refine (s.vanishesOnPositiveBars.comp _).ext
    ((cmp_vanishesOnPositiveBars _ _ _ t.vanishesOnPositiveBars).pre _ _) ?_
  intro a b c p q
  rw [mapFiber_comp, mapFiber_comp, Grassmann.mapFiber_barMap, mapFiber_comp, mapFiber_cmp,
    mapFiber_res, BalancedPairing.mapFiber_barMap, BalancedPairing.mapFiber_barMap]
  exact e a b c p q

/-- The compatibility of presentations detects equivalences on output. -/
lemma Intertwines.weakEq (e : s.Intertwines t f g h) (xs : s.IsDerivedPairing)
    (xt : t.IsDerivedPairing)
    (xf : WeakEq f.hom) (xg : WeakEq g.hom) (w : DGCat.MoritaEquivalence G) : WeakEq h.hom := by
  rw [← project_weakEq, ← WeakEq.right xs, e.bar]
  have ht : WeakEq t.barMap := xt
  exact (Morita.Bimodule.barMap_weakEquiv ((project_weakEq f).mpr xf)
      ((project_weakEq g).mpr xg)).comp
    ((MoritaObj.cmp_weakEq F H w _ _).comp (fun a c => ht (F.obj a) (H.obj c)))

lemma diagonal_fold (A : DG.DGCat) :
    (BalancedPairing.diagonal A).fold = (DGModule.compose.leftUnitor (Kernel.diagonal A)).hom := by
  apply DGModule.compose.ext
  intro a b c p q
  rw [send_fold]
  have w := DGModule.compose.send_leftUnitor (Kernel.diagonal A) a b c p q
  change (KernelPairings.mul A a b c).op p q = _
  rw [← left_diag]
  exact w.symm

lemma isDerivedPairing_diagonal (A : DG.DGCat) : (BalancedPairing.diagonal A).IsDerivedPairing := by
  rw [IsDerivedPairing, barMap, diagonal_fold]
  exact ((flat_diagonal A).first.augment_weakEq _).comp ((bimoduleMap_weakEq _).mpr (WeakEq.iso _))

end BalancedPairing
end KernelPairings

end

end OAI.CategoryTheory.DG

/-! Compatibility with external products. -/

namespace OAI.CategoryTheory.DG.KernelPairings

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG

open Grassmann Kernel

namespace FiberPairing

variable {A B C A' B' C' : Cochain} (s : FiberPairing A B C) (t : FiberPairing A' B' C')

def toEquivariantPairing : EquivariantPairing A B C where
  op := s.op
  evenLinear_left := s.left
  evenLinear_right := s.right
  stable := s.equivariant

def Represents (p : Pairing A B C) : Prop := ∀ x y, bi p x y = s.op x y

lemma represents_toEquivariantPairing : s.Represents s.toEquivariantPairing.pair :=
  s.toEquivariantPairing.bi_pair

lemma Represents.box {s : FiberPairing A B C} {t : FiberPairing A' B' C'} {p q}
    (h : s.Represents p) (h' : t.Represents q) :
    (s.box t).Represents (Tensor.pair p q) := by
  intro x y; revert x
  refine pair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro x x'; revert y
  refine pair_ext (by point_spine_rw) (by point_spine_rw) ?_
  intro y y'; rw [bi_tensor_pair, op_box, h x y, h' x' y']

end FiberPairing

section

variable {I J K I' J' K' : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
  {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'} {C' : Morita.IndexedCategory K'}
  (P : Morita.Bimodule A B) (P' : Morita.Bimodule A' B')
  {Q : Morita.Bimodule B C} {R : Morita.Bimodule A C} {Q' : Morita.Bimodule B' C'}
    {R' : Morita.Bimodule A' C'}

lemma represents_lpair (i : I × I')
    (i₂ : I × I') (j : J × J')
    {s : FiberPairing _ _ _} {t : FiberPairing _ _ _}
    (h : s.Represents (P.pairLeft i.1 i₂.1 j.1))
    (h' : t.Represents (P'.pairLeft i.2 i₂.2 j.2)) :
    (s.box t).Represents ((P.tensor P').pairLeft i i₂ j) :=
  h.box h'

lemma represents_rpair (i : I × I')
    (j : J × J') (j₂ : J × J')
    {s : FiberPairing _ _ _} {t : FiberPairing _ _ _}
    (h : s.Represents (P.pairRight i.1 j.1 j₂.1))
    (h' : t.Represents (P'.pairRight i.2 j.2 j₂.2)) :
    (s.box t).Represents ((P.tensor P').pairRight i j j₂) :=
  h.box h'

lemma represents_pairing (d : Morita.BalancedPairing P Q R) (d' : Morita.BalancedPairing P' Q' R')
    (i : I × I')
    (j : J × J') (k : K × K')
    {s : FiberPairing _ _ _} {t : FiberPairing _ _ _}
    (h : s.Represents (d.pairing i.1 j.1 k.1))
    (h' : t.Represents (d'.pairing i.2 j.2 k.2)) :
    (s.box t).Represents ((d.tensor d').pairing i j k) :=
  h.box h'

end

variable {A B C A' B' C' : DG.DGCat}

section

variable (P : Kernel A B) (P' : Kernel A' B')

lemma represents_left (a u b) : (left P a u b).Represents (P.bimodule.pairLeft u a b) :=
  fun x p => leftAct_bimodule P x p

lemma represents_right (a v b) : (right P a v b).Represents (P.bimodule.pairRight a v b) :=
  fun p y => rightAct_bimodule P y p

end

namespace BalancedPairing

variable {P : Kernel A B} {Q : Kernel B C} {R : Kernel A C}
  {P' : Kernel A' B'} {Q' : Kernel B' C'} {R' : Kernel A' C'}
  (s : KernelPairings.BalancedPairing P Q R) (s' : KernelPairings.BalancedPairing P' Q' R')

def barPairing : Grassmann.BalancedPairing P.bimodule Q.bimodule R.bimodule where
  pairing a b c := (s.fiberPairing a b c).toEquivariantPairing
  balance p y q := by rw [rightAct_bimodule, leftAct_bimodule]; exact s.balance _ _ _ _ p y q
  left x p q := by rw [leftAct_bimodule, leftAct_bimodule]; exact s.column _ _ _ _ x p q
  right p q z := by rw [rightAct_bimodule, rightAct_bimodule]; exact (s.row _ _ _ _ p q z).symm

def barAugmentation : Morita.BalancedPairing P.bimodule Q.bimodule R.bimodule :=
  s.barPairing.barAugmentation

lemma represents_barAugmentation (a b c) :
    (s.fiberPairing a b c).Represents (s.barAugmentation.pairing a b c) :=
  (s.fiberPairing a b c).represents_toEquivariantPairing

lemma barAugmentation_eq : s.barAugmentation.barMap.asHom = s.barMap :=
  (VanishesOnPositiveBars.barAugmentation _).ext s.vanishesOnPositiveBars (fun a b c p q => by
    rw [mapFiber_barAugmentation, BalancedPairing.mapFiber_barMap]
    exact s.represents_barAugmentation a b c p q)

lemma isDerivedPairing_iff : s.IsDerivedPairing ↔ s.barAugmentation.barMap.QuasiIso := by
  rw [IsDerivedPairing, ← barAugmentation_eq]; rfl

lemma represents_barAugmentation_tensor (a b c) :
    ((s.tensor s').fiberPairing a b c).Represents
      ((s.barAugmentation.tensor s'.barAugmentation).pairing a b c) :=
  represents_pairing P.bimodule P'.bimodule s.barAugmentation s'.barAugmentation a b c
    (s.represents_barAugmentation a.1 b.1 c.1) (s'.represents_barAugmentation a.2 b.2 c.2)

end BalancedPairing

/-! ## Comparing matrices -/

lemma FiberPairing.Represents.uniq {X Y Z : Cochain} {d : FiberPairing X Y Z} {p q : Pairing X Y Z}
    (h : d.Represents p) (h' : d.Represents q) : HEq p q := by
  have g : p.e = q.e := LinearMap.ext fun x => LinearMap.ext fun y =>
    (bi_compare p q).mp (fun x y => (h x y).trans (h' x y).symm) x y
  cases p; cases q; cases g; rfl

section

variable {I J K : Type} {X X' : Morita.IndexedCategory I} {Y Y' : Morita.IndexedCategory J}
  {Z Z' : Morita.IndexedCategory K}
  {P : Morita.Bimodule X Y} {P' : Morita.Bimodule X' Y'} {Q : Morita.Bimodule Y Z}
    {Q' : Morita.Bimodule Y' Z'}
  {R : Morita.Bimodule X Z} {R' : Morita.Bimodule X' Z'}

lemma bimodule_heq (x : X = X') (y : Y = Y')
    (e : P.c = P'.c)
    (l : ∀ a u b, HEq (P.pairLeft a u b) (P'.pairLeft a u b))
    (r : ∀ a b v, HEq (P.pairRight a b v) (P'.pairRight a b v)) :
    HEq P P' := by
  subst X'; subst Y'
  obtain ⟨⟨c, r₁, l₁, _⟩, _⟩ := P
  obtain ⟨⟨c', r₂, l₂, _⟩, _⟩ := P'
  have e' : c = c' := funext fun b => funext fun a =>
    congrArg (fun f => f a b) e
  subst c'

  have hl : l₁ = l₂ := funext fun b => funext fun a => funext fun u =>
    eq_of_heq (l a u b)
  have hr : r₁ = r₂ := funext fun v => funext fun b => funext fun a =>
    eq_of_heq (r a b v)
  subst l₂; subst r₂; rfl

lemma barAugmentation_quasi_iff (x : X = X') (y : Y = Y') (z : Z = Z')
    (p : HEq P P') (q : HEq Q Q') (r : HEq R R')
    (d : Morita.BalancedPairing P Q R) (d' : Morita.BalancedPairing P' Q' R')
    (h : ∀ a b c, HEq (d.pairing a b c) (d'.pairing a b c)) :
    d.barMap.QuasiIso ↔ d'.barMap.QuasiIso := by
  cases x; cases y; cases z
  cases p; cases q; cases r
  have : d.pairing = d'.pairing := by funext a b c; exact eq_of_heq (h a b c)
  cases d; cases d'; cases this; rfl

end

private lemma ofCat_heq {A B : DG.DGCat} (h : A = B) :
    HEq (Morita.IndexedCategory.ofCategory A) (Morita.IndexedCategory.ofCategory B) := by
  cases h; rfl

lemma dg_box (A A' : DG.DGCat) :
    Morita.IndexedCategory.ofCategory (A ⊗ A') = (Morita.IndexedCategory.ofCategory A).tensor
      (Morita.IndexedCategory.ofCategory A') := by
  have e :
      A ⊗ A' = ((Morita.IndexedCategory.ofCategory A).toCategory ⊗
          (Morita.IndexedCategory.ofCategory A').toCategory) :=
    congrArg₂ (fun X Y : DG.DGCat => X ⊗ Y) rfl rfl
  exact eq_of_heq (ofCat_heq e)

lemma tensorKernel_bimodule (P : Kernel A B) (P' : Kernel A' B') :
    HEq (KernelPairings.tensor P P').bimodule (P.bimodule.tensor P'.bimodule) := by
  refine bimodule_heq (dg_box A A') (dg_box B B') rfl ?_ ?_
  · rintro ⟨u, u'⟩ ⟨a, a'⟩ ⟨b, b'⟩
    refine (represents_left (KernelPairings.tensor P P') _ _ _).uniq ?_
    rw [left_tensor]
    exact represents_lpair P.bimodule P'.bimodule (u, u') (a, a') (b, b')
      (represents_left P a u b) (represents_left P' a' u' b')
  · rintro ⟨a, a'⟩ ⟨v, v'⟩ ⟨b, b'⟩
    refine (represents_right (KernelPairings.tensor P P') _ _ _).uniq ?_
    rw [right_tensor]
    exact represents_rpair P.bimodule P'.bimodule (a, a') (v, v') (b, b')
      (represents_right P a v b) (represents_right P' a' v' b')

namespace BalancedPairing

variable {P : Kernel A B} {Q : Kernel B C} {R : Kernel A C}
  {P' : Kernel A' B'} {Q' : Kernel B' C'} {R' : Kernel A' C'}
  {s : KernelPairings.BalancedPairing P Q R} {s' : KernelPairings.BalancedPairing P' Q' R'}

lemma IsDerivedPairing.tensor (h : s.IsDerivedPairing) (h' : s'.IsDerivedPairing) :
    (s.tensor s').IsDerivedPairing := by
  rw [isDerivedPairing_iff]
  exact (barAugmentation_quasi_iff (dg_box A A') (dg_box B B') (dg_box C C')
      (tensorKernel_bimodule P P') (tensorKernel_bimodule Q Q') (tensorKernel_bimodule R R')
      (s.tensor s').barAugmentation (s.barAugmentation.tensor s'.barAugmentation)
      (fun a b c => ((s.tensor s').represents_barAugmentation a b c).uniq (s.represents_barAugmentation_tensor s' a b c))).mpr
    (Morita.BalancedPairing.tensor_quasi _ _ ((isDerivedPairing_iff s).mp h) ((isDerivedPairing_iff s').mp h'))

variable {A₀ B₀ C₀ : DG.DGCat} {P₀ : Kernel A₀ B₀} {Q₀ : Kernel B₀ C₀} {R₀ : Kernel A₀ C₀}
  {s₀ : KernelPairings.BalancedPairing P₀ Q₀ R₀}
  {F : A₀ ⟶ A ⊗ A'} {G : B₀ ⟶ B ⊗ B'} {H : C₀ ⟶ C ⊗ C'}

lemma ofPullTensor_weakEq (f : Split F G P₀ P P') : WeakEq (ofPullTensor f).hom ↔ WeakEq f := by
  have hl : WeakEq f ↔ ∀ a b, WeakEq (pullTensorApp f a b) :=
    ⟨fun h a b => h (a, b), fun h x => h x.1 x.2⟩
  have hr (g : Over F G P₀ (KernelPairings.tensor P P')) :
      WeakEq g.hom ↔ ∀ a b, WeakEq (tensorApp g a b) :=
    ⟨fun h a b => h (a, b), fun h x => h x.1 x.2⟩
  rw [hl, hr, app_of]

lemma SplitCompatible.weakEq {f : Split F G P₀ P P'} {g : Split G H Q₀ Q Q'}
    {h : Split F H R₀ R R'}
    (e : s₀.SplitCompatible s s' f g h)
    (x₀ : s₀.IsDerivedPairing) (x : s.IsDerivedPairing) (x' : s'.IsDerivedPairing)
    (wf : WeakEq f) (wg : WeakEq g) (w : DGCat.MoritaEquivalence G) :
    WeakEq h :=
  (ofPullTensor_weakEq h).mp ((splitCompatible_iff.mp e).weakEq x₀ (x.tensor x')
    ((ofPullTensor_weakEq f).mpr wf) ((ofPullTensor_weakEq g).mpr wg) w)

end BalancedPairing

end

end OAI.CategoryTheory.DG.KernelPairings
