import OAI.CategoryTheory.BigradedDG.Morita.Adjunction
import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction
import OAI.CategoryTheory.DG.Height

/-!
Truncation of nonpositive categories and lifting maps of cohomology categories to diagrams.
-/

namespace OAI.CategoryTheory.DG.Height

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG
open _root_.CategoryTheory Functor Category
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {P Q R : Morita.Bimodule A B} {w : Height}

structure NonpositiveCategories (w : Height) (A : Morita.IndexedCategory I)
    (B : Morita.IndexedCategory J) :
    Prop where
  left (i k) : w.Nonpositive (A.homComplex i k)
  right (j k) : w.Nonpositive (B.homComplex j k)

def NonpositiveBimodule (w : Height) (P : Morita.Bimodule A B) :=
  ∀ i j, w.Nonpositive (P.c i j)

def NonnegativeBimodule (w : Height) (P : Morita.Bimodule A B) :=
  ∀ i j, w.Nonnegative (P.c i j)

namespace NonpositiveCategories

def truncateBelow (b : w.NonpositiveCategories A B) (P : Morita.Bimodule A B) :
    Morita.Subbimodule P where
  entry i j := w.cut 0 (P.c i j)
  left i k j a _ h := w.cut_pair (k := 0) (l := 0) (P.pairLeft i k j) ((b.left i k).mem a) h
  right i j k _ a h :=
    w.cut_pair (k := 0) (l := 0) (P.pairRight i j k) h ((b.right k j).mem a)

lemma low_exists (b : w.NonpositiveCategories A B) (p : ∀ i j, w.CohomologyNonpositive (P.c i j)) :
    ∃ P', w.NonpositiveBimodule P' ∧ ∃ f : P' ⟶ P, WeakEq f :=
  ⟨_, fun _ _ => nonpositive_cut, (b.truncateBelow P).inc.asHom,
    fun i j => (quasi_iff_total _).mpr
      (w.class_bij (X := P.c i j) (fun d l x g => p i j d x g l))⟩

open Limits

local instance : HasZeroMorphisms (Morita.Bimodule A B) :=
  (Morita.Bimodule.kernels A B).fullyFaithfulFunctor.hasZeroMorphisms

local instance (i j) :
    PreservesColimitsOfSize.{0, 0} (Morita.Bimodule.component (A := A) (B := B) i j) :=
  inferInstanceAs (PreservesColimitsOfSize.{0, 0}
    ((Morita.Bimodule.kernels A B).functor ⋙ DGModule.ev (i, j)))

local instance (i j) :
    (Morita.Bimodule.component (A := A) (B := B) i j).PreservesZeroMorphisms :=
  inferInstanceAs (((Morita.Bimodule.kernels A B).functor ⋙ DGModule.ev (i, j)).PreservesZeroMorphisms)

def tail (b : w.NonpositiveCategories A B) (P : Morita.Bimodule A B) : Morita.Subbimodule P where
  entry i j := w.tail (P.c i j)
  left i k j a _ := pair_right_tail (P.pairLeft i k j) (b.left i k) a
  right i j k _ a h := pair_left_tail (P.pairRight i j k) (b.right k j) h a

variable (b : w.NonpositiveCategories A B)

def truncateAboveObj (P : Morita.Bimodule A B) : Morita.Bimodule A B :=
  cokernel (b.tail P).inc.asHom

def reduce (P : Morita.Bimodule A B) : P ⟶ b.truncateAboveObj P := cokernel.π _

local instance reduce_epi (P : Morita.Bimodule A B) : Epi (b.reduce P) :=
  inferInstanceAs (Epi (cokernel.π _))

private theorem map_exists (f : P ⟶ Q) :
    ∃ g, b.reduce P ≫ g = f ≫ b.reduce Q := by
  let u := (b.tail Q).lift ((b.tail P).inc.asHom ≫ f)
    (fun i j x => tail_map (f.app i j) (Subtype.property x))
  exact ⟨cokernel.map _ _ u.asHom f rfl, cokernel.π_desc ..⟩

private def truncateAboveMap (f : P ⟶ Q) := (b.map_exists f).choose

private lemma square (f : P ⟶ Q) :
    b.reduce P ≫ b.truncateAboveMap f = f ≫ b.reduce Q :=
  (b.map_exists f).choose_spec

def truncateAbove : Morita.Bimodule A B ⥤ Morita.Bimodule A B where
  obj := b.truncateAboveObj
  map := b.truncateAboveMap
  map_id P := by rw [← cancel_epi (b.reduce P), square, id_comp,comp_id]
  map_comp {P Q R} f g := by
    rw [← cancel_epi (b.reduce P), square, ← assoc, square, assoc, assoc, square]

def quotientMap : 𝟭 _ ⟶ b.truncateAbove where
  app := b.reduce
  naturality _ _ f := (b.square f).symm

private lemma high_aux {X Y : Cochain}
    (p : X ⟶ Y) [Epi p]
    (hp : ((w.tail X).inc : _ ⟶ _) ≫ p = 0) :
    w.Nonnegative Y := by
  intro d y g l
  obtain ⟨x, rfl⟩ := (Chains.epi_iff p).mp inferInstance y
  have n := tail_neg (X.cx.mem_component.mpr (X.cx.proj_idempotent d x)) l
  rw [← Y.cx.mem_component.mp g]
  exact (hom_proj p d x).symm.trans (Chains.app_eq (X := (w.tail X).c) ⟨_, n⟩ hp)

lemma high_bound (P : Morita.Bimodule A B) : w.NonnegativeBimodule (b.truncateAbove.obj P) := by
  intro i j
  let F : Morita.Bimodule A B ⥤ Cochain := Morita.Bimodule.component i j
  have hp := F.congr_map (cokernel.condition (b.tail P).inc.asHom)
  rw [F.map_comp, F.map_zero] at hp
  exact high_aux (F.map (b.reduce P)) hp

lemma quotientMap_quasiIso (p : ∀ i j, w.CohomologyNonnegative (P.c i j)) :
    WeakEq (b.quotientMap.app P) := by
  intro i j
  let F : Morita.Bimodule A B ⥤ Cochain := Morita.Bimodule.component i j
  let f := (b.tail P).inc.asHom
  change WeakEq (F.map (cokernel.π f))
  rw [← (WeakEq.iso (PreservesCokernel.iso F f).hom).left, PreservesCokernel.π_iso_hom]
  have : Mono (F.map f) := (Chains.mono_iff _).mpr Subtype.val_injective
  exact (Chains.weakEq_g_iff (Chains.cokernel_short (F.map f))).mpr
    (p i j).acyclic_tail

end NonpositiveCategories

end

end OAI.CategoryTheory.DG.Height

/-! Low→`NonnegativeBimodule` derived maps are strict and calculated on classes. -/

namespace OAI.CategoryTheory.DG.Height

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG
open _root_.CategoryTheory Functor Category
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {P Q R : Morita.Bimodule A B} {w : Height}

namespace NonpositiveCategories
variable (b : w.NonpositiveCategories A B)

lemma ext (p : w.NonpositiveBimodule P) (q : w.NonnegativeBimodule Q) (f g : P ⟶ Q)
    (h : ∀ i j (x : P.cohomology i j), DerivedHom.fiberH (ho f) x = DerivedHom.fiberH (ho g) x) :
    f = g := by
  simp only [DerivedHom.fiberH_ho] at h
  exact Morita.Bimodule.app_ext (fun i j => hom_ext (p i j) (q i j) _ _ (h i j))

lemma ho_inj (p : w.NonpositiveBimodule P) (q : w.NonnegativeBimodule Q) :
    Injective (ho : (P ⟶ Q) → _) :=
  fun _ _ h => ext p q _ _ fun _ _ _ => by rw [h]

include b
lemma lift_strict (p : w.NonpositiveBimodule P) (q : w.NonnegativeBimodule Q)
    (u : ∀ i j, Morita.CohomologyMap (P.c i j) (Q.c i j))
    (l : ∀ i k j (a : A.cohomHom i k) x, u k j (a ▷ x) = a ▷ u i j x)
    (r : ∀ i j k x (a : B.cohomHom k j), u i k (x ◁ a) = u i j x ◁ a) :
    ∃ f : P ⟶ Q, ∀ i j x, DerivedHom.fiberH (ho f) x = u i j x := by
  choose f hf using fun i j => (u i j).exists_chainLift
  refine ⟨⟨⟨(fun j i => f i j), ?_, ?_⟩⟩, ?_⟩

  · intro k j i
    refine pair_square (p i j) (b.right k j) (q i k) (P.pairRight ..) (Q.pairRight ..)
      (f i j) (B.homComplex k j).id (f i k) ?_
    intro x y
    rw [mapH_id]
    have := r i j k x y
    rw [← hf, ← hf] at this
    exact this
  · intro j i k
    refine pair_square (b.left i k) (p i j) (q k j) (P.pairLeft ..) (Q.pairLeft ..)
      (A.homComplex i k).id (f i j) (f k j) ?_
    intro x y
    rw [mapH_id]
    have := l i k j x y
    rw [← hf, ← hf] at this
    exact this
  · intro i j x
    rw [DerivedHom.fiberH_ho, ← hf]
    rfl

theorem exists_strict_map (p : w.NonpositiveBimodule P) (q : w.NonnegativeBimodule Q)
    (u : DerivedHom P Q) :
    ∃ f, ho f = u := by
  obtain ⟨f, hf⟩ := b.lift_strict p q (fun _ _ => u.fiberH)
    (fun _ _ _ => u.fiberH_leftAct) (fun _ _ _ => u.fiberH_rightAct)
  refine ⟨f, ?_⟩
  obtain ⟨S, r, T, g, s, hr, hs, e⟩ := cofibrationAxioms.zig u
  have := hr.isIso
  have := hs.isIso
  obtain ⟨X, l, i, hi⟩ := b.low_exists (P := S) fun x y =>
    (p x y).below.of_injective _ (DerivedHom.fiberH_bijective (ho r) x y).injective
  have := hi.isIso
  have := (b.quotientMap_quasiIso fun x y =>
    (q x y).above.of_bijective _ (DerivedHom.fiberH_bijective (ho s) x y)).isIso
  rw [← cancel_epi (ho r), ← cancel_mono (ho s), assoc, assoc,
    ← cancel_epi (ho i), ← cancel_mono (ho (b.quotientMap.app T)), e]
  simp only [← ho_comp]
  congr 1
  refine NonpositiveCategories.ext l (b.high_bound T) _ _ fun x y z => ?_
  simp only [ho_comp, ← e, DerivedHom.fiberH_comp, hf]

private theorem determined_by_cohomology_of_nonnegative (p : w.NonpositiveBimodule P)
    (q : w.NonnegativeBimodule Q) :
    DetectedOnCohomology P Q := by
  intro u v e
  obtain ⟨f, rfl⟩ := b.exists_strict_map p q u
  obtain ⟨g, rfl⟩ := b.exists_strict_map p q v
  rw [NonpositiveCategories.ext p q f g e]

theorem determined_by_cohomology (p : w.NonpositiveBimodule P)
    (q : ∀ i j, w.CohomologyNonnegative (Q.c i j)) :
    DetectedOnCohomology P Q :=
  (b.determined_by_cohomology_of_nonnegative p (b.high_bound Q)).iso (Iso.refl _)
    (b.quotientMap_quasiIso q).isoHo.symm

theorem lift_cohomology_map (p : w.NonpositiveBimodule P) (q : ∀ i j, w.CohomologyNonnegative
      (Q.c i j))
    (u : ∀ i j, Morita.CohomologyMap (P.c i j) (Q.c i j))
    (l : ∀ i k j (a : A.cohomHom i k) x, u k j (a ▷ x) = a ▷ u i j x)
    (r : ∀ i j k x (a : B.cohomHom k j), u i k (x ◁ a) = u i j x ◁ a) :
    ∃ v : DerivedHom P Q, ∀ i j x, v.fiberH x = u i j x := by
  let e := (b.quotientMap_quasiIso q).isoHo
  let s : DerivedHom Q (b.truncateAbove.obj Q) := e.hom
  obtain ⟨g, h⟩ := b.lift_strict p (b.high_bound Q)
    (fun i j => s.fiberH.comp (u i j)) (by
      intro _ _ _ a x; exact (congrArg s.fiberH (l _ _ _ a x)).trans (s.fiberH_leftAct ..))
    (by intro _ _ _ x a; exact (congrArg s.fiberH (r _ _ _ x a)).trans (s.fiberH_rightAct ..))
  refine ⟨ho g ≫ e.inv, fun i j x => ?_⟩
  rw [DerivedHom.fiberH_comp, h]
  change DerivedHom.fiberH e.inv (DerivedHom.fiberH e.hom (u i j x)) = _
  rw [← DerivedHom.fiberH_comp, Iso.hom_inv_id, DerivedHom.fiberH_id]

theorem lifts_diagrams (p : w.NonpositiveBimodule P) (q : ∀ i j, w.CohomologyNonnegative
      (Q.c i j)) :
    LiftsCones P Q := by
  intro K _ X h u hu
  let s : X ⟶ X ⋙ b.truncateAbove := whiskerLeft X b.quotientMap
  have hs : WeakEq s := by
    intro k
    obtain ⟨e⟩ := h k
    exact b.quotientMap_quasiIso fun i j => (q i j).of_injective _
      (DerivedHom.fiberH_bijective e.hom i j).injective
  choose f hf using fun k => b.exists_strict_map p (b.high_bound (X.obj k)) (u k ≫ ho (s.app k))
  have n : ∀ ⦃j k⦄ (a : j ⟶ k),
      ((const K).obj P).map a ≫ f k = f j ≫ (X ⋙ b.truncateAbove).map a := by
    intro j k a
    change 𝟙 P ≫ f k = _
    rw [id_comp]
    apply ho_inj p (b.high_bound _)
    rw [ho_comp, hf, hf, assoc, ← ho_comp, ← s.naturality,
      ho_comp, ← assoc, hu]
  have := hs.isIso
  refine ⟨ho (show _ ⟶ X ⋙ b.truncateAbove from ⟨f, n⟩) ≫ inv (ho s), fun k => ?_⟩
  rw [← cancel_mono (hoEval k (ho s)), ← HoAction.comp, assoc, IsIso.inv_hom_id,
    comp_id, hoEval_ho, hoEval_ho]
  exact hf k

end NonpositiveCategories

end

end OAI.CategoryTheory.DG.Height
