module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeLimit
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
import Mathlib.Algebra.Homology.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeEnds

/-!
# Applying a bounded resolution

If sending a complex map to a quasi-iso holds after functors in positive
degrees of a bounded exact resolution, it holds after the resolved functor
too (degree zero). Also, taking a limit (exact shape).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

namespace BSD.SharedCat

variable {A : Type*} [Category* A] [HasZeroMorphisms A]
  {C : Type*} [Category* C] [Abelian C]
  {K L : CochainComplex A ℤ}

/-- `f` is a quasi-isomorphism when tested by `F`. -/
@[expose] public def TestQi (f : K ⟶ L) (F : A ⥤ C) [F.PreservesZeroMorphisms] : Prop :=
  QuasiIso ((F.mapHomologicalComplex _).map f)

namespace TestQi

variable {f : K ⟶ L} {F G : A ⥤ C} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

public lemma iso (h : TestQi f F) (e : F ≅ G) : TestQi f G := by
  let i := NatIso.mapHomologicalComplex e (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (i.app K) (i.app L) (i.hom.naturality f).symm)).mp h

public lemma zero (h : ∀ a, IsZero (F.obj a)) : TestQi f F := by
  unfold TestQi
  have : IsIso ((F.mapHomologicalComplex _).map f) := by
    have : ∀ i, IsIso (((F.mapHomologicalComplex _).map f).f i) :=
      fun i => (h (K.X i)).isIso (h (L.X i)) _
    exact Hom.isIso_of_components _
  infer_instance

lemma ses {H : A ⥤ C} [H.PreservesZeroMorphisms]
    (i : F ⟶ G) (p : G ⟶ H) (e : ∀ a, IsSES (i.app a) (p.app a)) (h : TestQi f H) :
    TestQi f F ↔ TestQi f G := by
  have s (X : CochainComplex A ℤ) :
      IsSES ((i.mapHomologicalComplex _).app X) ((p.mapHomologicalComplex _).app X) :=
    .of_f fun _ => e _
  have d := (s K).ladder (s L) _ _ _
    ((i.mapHomologicalComplex _).naturality f) ((p.mapHomologicalComplex _).naturality f)
  exact ⟨fun hf => d.quasiIso₂ hf h, d.quasiIso₁ h⟩

lemma cycles_ses (M : CochainComplex C ℤ) (h : M.Acyclic) (i j : ℤ) (e : i + 1 = j) :
    IsSES (M.iCycles i) (M.toCycles i j) := by
  refine ⟨?_, inferInstance, ?_⟩
  · rw [← exactPair_comp_mono_iff (M.iCycles j), toCycles_i]
    exact .of_isKernel _ (M.cyclesIsKernel _ _ (by simpa))
  · have p : (ComplexShape.up ℤ).prev j = i := (ComplexShape.up ℤ).prev_eq' e
    subst i
    exact ShortComplex.Exact.epi_toCycles (h j)

lemma step (R : A ⥤ CochainComplex C ℤ) [R.PreservesZeroMorphisms]
    (h : ∀ a, (R.obj a).Acyclic) (i j : ℤ) (e : i + 1 = j)
    (hq : TestQi f (R ⋙ cyclesFunctor C _ j)) :
    TestQi f (R ⋙ cyclesFunctor C _ i) ↔ TestQi f (R ⋙ eval C _ i) := by
  let u : R ⋙ cyclesFunctor C _ i ⟶ R ⋙ eval C _ i :=
    { app := fun a => (R.obj a).iCycles i
      naturality := fun _ _ g => cyclesMap_i (R.map g) i }
  let v : R ⋙ eval C _ i ⟶ R ⋙ cyclesFunctor C _ j :=
    { app := fun a => (R.obj a).toCycles i j
      naturality := by
        intro a b g
        change (R.map g).f i ≫ (R.obj b).toCycles i j =
          (R.obj a).toCycles i j ≫ cyclesMap (R.map g) j
        rw [← cancel_mono ((R.obj b).iCycles j)]
        simp }
  exact ses u v (fun a => cycles_ses _ (h a) _ _ e) hq

public lemma resolution (R : A ⥤ CochainComplex C ℤ) [R.PreservesZeroMorphisms]
    (h : ∀ a, (R.obj a).Acyclic) (hl : ∀ a, IsZero ((R.obj a).X (-1)))
    (N : ℤ) (hu : ∀ n ≥ N, ∀ a, IsZero ((R.obj a).X n))
    (q : ∀ n > 0, TestQi f (R ⋙ eval C _ n)) :
    TestQi f (R ⋙ eval C _ 0) := by
  have top n (hn : N ≤ n) : TestQi f (R ⋙ cyclesFunctor C _ n) :=
    zero fun a => show IsZero ((R.obj a).cycles n) from .of_mono ((R.obj a).iCycles n) (hu n hn a)
  have ok n : 0 < n → TestQi f (R ⋙ cyclesFunctor C _ n) := by
    induction n using Int.inductionOn' (b := N) with
    | zero => exact fun _ => top N le_rfl
    | succ k hk => exact fun _ => top _ (by omega)
    | pred k _ ih =>
      intro hk
      exact (step R h _ k (by omega) (ih (by omega))).mpr (q _ hk)
  refine (step R h 0 1 rfl (ok 1 (by decide))).mp (zero fun a => ?_)
  have := (cycles_ses _ (h a) (-1) 0 rfl).epi
  change IsZero ((R.obj a).cycles 0)
  exact .of_epi ((R.obj a).toCycles (-1) 0) (hl a)

public lemma of_lim {J : Type*} [Category* J] [HasLimitsOfShape J C]
    [HasExactLimitsOfShape J C]
    (X : A ⥤ J ⥤ C) [X.PreservesZeroMorphisms]
    (h : ∀ j, TestQi f (X ⋙ (evaluation _ _).obj j)) :
    TestQi f (X ⋙ lim) := by
  have : QuasiIso ((X.mapHomologicalComplex _).map f) :=
    (quasiIso_iff_evaluation _).mpr h
  have := (lim (J := J) (C := C)).additive_of_preserves_binary_products
  exact quasiIso_map_of_preservesHomology ((X.mapHomologicalComplex _).map f) lim

universe w

variable {I : Type w} [HasProducts.{w} C] [AB4StarOfSize.{w} C]

open Cell

set_option backward.isDefEq.respectTransparency false in
lemma term [Preorder I] (c : Cell I)
    (X : A ⥤ I ⥤ C) [X.PreservesZeroMorphisms] (n : ℤ)
    (h : ∀ i, c.deg i = n → TestQi f (X ⋙ (evaluation _ _).obj i)) :
    TestQi f ((X ⋙ c.cochainFunctor) ⋙ eval C _ n) := by
  let S := {i // c.deg i = n}
  -- As for preservation of colimits, factor through the discrete tuple.
  let Y : A ⥤ Discrete S ⥤ C :=
    { obj := fun a => Discrete.functor fun i => (X.obj a).obj i
      map := fun g => Discrete.natTrans fun i => (X.map g).app i.as.val
      map_id := by intros; ext; exact NatTrans.congr_app (X.map_id _) _
      map_comp := by intros; ext; exact NatTrans.congr_app (X.map_comp _ _) _ }
  have : Y.PreservesZeroMorphisms :=
    ⟨fun _ _ => NatTrans.ext (by funext; exact NatTrans.congr_app (X.map_zero _ _) _)⟩
  refine (of_lim (f := f) Y fun i => h i.as.val i.as.property).iso ?_
  refine NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} g => ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  apply c.π_ext (X.obj b)
  intro i hi
  change _ = (c.cochainMap (X.map g)).f n ≫ _
  rw [cochainMap_π]
  unfold π proj
  rw [_root_.dite_eq_left hi, _root_.dite_eq_left hi]
  exact limMap_π (Y.map g) ⟨⟨i,hi⟩⟩

/-- Test via an (augmented) Čech cube; return to its apex. -/
public lemma cube_apex [LinearOrder I]
    (X : A ⥤ Finset I ⥤ C) [X.PreservesZeroMorphisms]
    (h : ∀ a, ((cube I).cochain (X.obj a)).Acyclic)
    (N : ℕ) (hu : ∀ a s, N < s.card → IsZero ((X.obj a).obj s))
    (q : ∀ (s : Finset I), s.Nonempty → TestQi f (X ⋙ (evaluation _ _).obj s)) :
    TestQi f (X ⋙ (evaluation _ _).obj ∅) := by
  have t : TestQi f ((X ⋙ (cube I).cochainFunctor) ⋙ eval C _ 0) := by
    refine resolution _ h ?_ (N+1) ?_ ?_
    · exact fun a => (cube I).isZero_cochain_X (X.obj a) _ fun i hi => by
        rw [cube_deg] at hi
        omega
    · exact fun n hn a => (cube I).isZero_cochain_X (X.obj a) _ fun i hi =>
        hu _ _ (by rw [cube_deg] at hi; omega)
    · exact fun n hn => term _ _ _ fun i hi =>
        q i (Finset.card_pos.mp (by rw [cube_deg] at hi; omega))
  exact t.iso (NatIso.ofComponents (fun a => @asIso _ _ _ _ _ (Cube.solo_empty.isIso_π (X.obj a)))
    fun g => (cube I).cochainMap_π (X.map g) 0 ∅)

end TestQi

public lemma quasiIso_zero_iff (X : CochainComplex C ℤ) :
    QuasiIso (0 : X ⟶ X) ↔ X.Acyclic := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap,
    homologyMap_zero, Acyclic, exactAt_iff_isZero_homology]
  refine forall_congr' fun i => ⟨?_, fun h => h.isIso h _⟩
  rintro ⟨⟨g,h,-⟩⟩
  exact (IsZero.iff_id_eq_zero _).mpr (h.symm.trans (by simp))

public lemma testQi_zero_iff (X : CochainComplex A ℤ)
    (F : A ⥤ C) [F.PreservesZeroMorphisms] :
    TestQi (0 : X ⟶ X) F ↔ ((F.mapHomologicalComplex _).obj X).Acyclic := by
  rw [TestQi, Functor.map_zero, quasiIso_zero_iff]

/-! Also detect preservation of short exact sequences. No zero object in A
needed: place the sequence in a triperiodic complex with zero separators. -/
namespace Triple

inductive Pos | a | b | c

def Pos.left : Pos → Pos | .a => .c | .b => .a | .c => .b
def Pos.right : Pos → Pos | .a => .b | .b => .c | .c => .a

def p (i : ℤ) : Pos := if i % 3 = 0 then .a else if i % 3 = 1 then .b else .c

lemma p_left (i : ℤ) : p (i-1) = (p i).left := by
  unfold p; split_ifs <;> first | rfl | omega

lemma p_right (i : ℤ) : p (i+1) = (p i).right := by
  unfold p; split_ifs <;> first | rfl | omega

lemma p_surj : Function.Surjective p := by
  rintro (_|_|_)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

variable (S : ShortComplex A)

def obj : Pos → A | .a => S.X₁ | .b => S.X₂ | .c => S.X₃

def d : ∀ i j, obj S i ⟶ obj S j
  | .a, .b => S.f
  | .b, .c => S.g
  | _, _ => 0

lemma sq (i : Pos) : d S i.left i ≫ d S i i.right = 0 := by
  cases i
  · exact Limits.zero_comp ..
  · exact S.zero
  · exact Limits.comp_zero ..

def repeat₃ : CochainComplex A ℤ where
  X i := obj S (p i)
  d i j := if i + 1 = j then d S (p i) (p j) else 0
  shape _ _ h := _root_.ite_eq_right h
  d_comp_d' := by
    intro i j k h k'
    change i + 1 = j at h
    change j + 1 = k at k'
    rw [_root_.ite_eq_left h, _root_.ite_eq_left k', ← (show j - 1 = i by omega), ← k',
      p_left, p_right]
    exact sq ..

variable (F : A ⥤ C) [F.PreservesZeroMorphisms]

lemma exactAt (i : ℤ) :
    ((F.mapHomologicalComplex _).obj (repeat₃ S)).ExactAt i ↔
    ExactPair (F.map (d S (p i).left (p i))) (F.map (d S (p i) (p i).right)) := by
  refine Iff.trans ⟨fun h => ShortComplex.Exact.pair h, fun h => h.exact⟩ ?_
  let M := (F.mapHomologicalComplex _).obj (repeat₃ S)
  change ExactPair (M.d _ i) (M.d i _) ↔ _
  rw [show (ComplexShape.up ℤ).prev i = i - 1 by simp,
    show (ComplexShape.up ℤ).next i = i + 1 by simp]
  change ExactPair
    (F.map (if i - 1 + 1 = i then d S (p (i-1)) (p i) else 0))
    (F.map (if i + 1 = i + 1 then d S (p i) (p (i+1)) else 0)) ↔ _
  rw [_root_.ite_eq_left (by omega), _root_.ite_eq_left rfl, p_left, p_right]

lemma acyclic :
    ((F.mapHomologicalComplex _).obj (repeat₃ S)).Acyclic ↔ IsSES (F.map S.f) (F.map S.g) := by
  unfold Acyclic
  simp only [exactAt]
  rw [← p_surj.forall
      (p := fun i => ExactPair (F.map (d S i.left i)) (F.map (d S i i.right)))]
  constructor
  · intro h
    exact ⟨h .b, (h .a).mono_iff.mpr (F.map_zero _ _), (h .c).epi_iff.mpr (F.map_zero _ _)⟩
  · rintro h (_|_|_)
    · change ExactPair (F.map 0) (F.map S.f)
      rw [F.map_zero]
      exact ⟨by simp, (ShortComplex.exact_iff_mono _ rfl).mpr h.mono⟩
    · exact h.toExactPair
    · change ExactPair (F.map S.g) (F.map 0)
      rw [F.map_zero]
      exact ⟨by simp, (ShortComplex.exact_iff_epi _ rfl).mpr h.epi⟩

end Triple

/-- Recognize short exactness via a trial complex and its zero endomorphism. -/
public lemma exists_test_ses (C : Type*) [Category* C] [Abelian C] (S : ShortComplex A) :
    ∃ X : CochainComplex A ℤ, ∀ (F : A ⥤ C) [F.PreservesZeroMorphisms],
      TestQi (0 : X ⟶ X) F ↔ IsSES (F.map S.f) (F.map S.g) :=
  ⟨Triple.repeat₃ S, fun F _ => (testQi_zero_iff _ _).trans (Triple.acyclic S F)⟩

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
