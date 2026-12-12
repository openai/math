import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.CategoryTheory.GroupoidCoefficients.GroupoidSystems
import OAI.CategoryTheory.GroupoidCoefficients.Pushouts

/-!
Excision and preservation of essential surjectivity for groupoid systems.
-/

/-! `DKEquivalence`, coverage, and excision for a coefficient system. The label-free versions
(no inclusions prescribed). Also stable under rescaling on each edge of the square. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory DG OAI.Geometry.Skein.EnhancedSewing

variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
variable {X Y Z T : PresentedGroupoid}

namespace GroupoidSystem
open DG.DGCat

variable (D : GroupoidSystem S) (B : GroupSplitting h S R)

def PreservesEssSurj : Prop :=
  ∀ ⦃X Y : PresentedGroupoid⦄ (F : X.V ⥤ Y.V) [F.EssSurj], EssSurjH₀ (D.mapCategory B F)

structure HasExcision : Prop where
  preservesEssSurj : D.PreservesEssSurj B
  dk ⦃X Y : PresentedGroupoid⦄ (F : X.V ⥤ Y.V) [F.IsEquivalence] : DKEquivalence (D.mapCategory B F)
  bc ⦃X Y Z T : PresentedGroupoid⦄ {i : X.V ⥤ Y.V} {j : X.V ⥤ Z.V} {u : Y.V ⥤ T.V} {v : Z.V ⥤ T.V}
    (w : ThinPushout i j u v) :
    BeckChevalley (D.mapCategory B i) (D.mapCategory B j) (D.mapCategory B u) (D.mapCategory B v)

variable {D B}

theorem HasExcision.ess (r : D.HasExcision B) (F : X.V ⥤ Y.V) [F.EssSurj] :
    EssSurjH₀ (D.mapCategory B F) :=
  r.preservesEssSurj F

variable {i : X.V ⥤ Y.V} {j : X.V ⥤ Z.V} {u : Y.V ⥤ T.V} {v : Z.V ⥤ T.V}
    {a b c d : ℂ}

theorem Map.preservesEssSurj {P' N' : Type} [Group P'] [Group N'] {S' : DilationGroup P'}
    {R' : DilationGroup N'}
    {B' : GroupSplitting h S' R'} {E : GroupoidSystem S'}
    (r : GroupMap B' B) (m : D.Map E r.p)
    (h : D.PreservesEssSurj B) :
    E.PreservesEssSurj B' := by
  intro X Y F _ y
  obtain ⟨x, hx⟩ := h F y
  exact ⟨x, Morita.BundledCategory.Isomorphic.map (quasiFunctor (m.component r Y)) hx⟩

end GroupoidSystem

end

end OAI.CategoryTheory.GroupoidCoefficients
