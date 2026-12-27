module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Target
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.FTag.Outer
public import Mathlib.RingTheory.Finiteness.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EW.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Subobjects
import OAI.NumberTheory.BirchSwinnertonDyer.MapExact

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Wire for formal evaluation

Extends from f.g. groups by colimits (before outer Pro); see also Tensor.
-/

namespace BSD.P3.Raw.Sheet

open SharedCat Formal _root_.HomologicalComplex HomologicalComplex

variable {C : P4.Context} (D : Sheet C)

def wTag : Tags (incl C) D.W :=
  let F := D.W ⋙ incl C
  have : Mono (EW.compare F) := NatTrans.mono_of_mono_app _
  FTag.single (EW.compare F)

@[expose] section

variable (c : Child)

abbrev WC : ModuleCat ℤ ⥤ IP C := D.wTag.child c

lemma zero_WC : IsZero (D.WC .k) := isZero_zero _

instance : PreservesColimits (D.WC c) := by
  cases c
  · exact Functor.preservesColimitsOfSize_of_isZero _ D.zero_WC
  all_goals exact inferInstanceAs (PreservesColimits (EW.hull (D.W ⋙ incl C)))

instance : PreservesFiniteLimits (D.WC c) := by
  cases c
  · have := Functor.preservesLimitsOfSize_of_isZero.{0,0} _ D.zero_WC; infer_instance
  all_goals exact EW.exact_hull (D.W ⋙ incl C)

instance : IsIso D.wTag.bf := by
  exact inferInstanceAs (IsIso (𝟙 (EW.hull (D.W ⋙ incl C))))

lemma wTag_ba (M : ModuleCat ℤ) [Module.Finite ℤ M] : IsIso (D.wTag.ba.app M) :=
  EW.iso_compare_fg (D.W ⋙ incl C) M

abbrev wTagObj (M : ModuleCat ℤ) :
    FTag ((incl C).obj (D.W.obj M)) := D.wTag.app M

abbrev pwTag : Tags (castOut C) D.PW := D.wTag.outerTags

abbrev PWC : ModuleCat ℤ ⥤ PIP C := D.WC c ⋙ Pro.const

instance : IsIso D.pwTag.bf :=
  inferInstanceAs (IsIso (Functor.whiskerRight D.wTag.bf Pro.const))

lemma pwTag_ba (M : ModuleCat ℤ) [Module.Finite ℤ M] : IsIso (D.pwTag.ba.app M) := by
  have := D.wTag_ba M
  change IsIso (Pro.const.map (D.wTag.ba.app M) ≫ (Pro.mapConstIso (incl C) (D.W.obj M)).inv)
  infer_instance

abbrev CWC : CochainComplex (ModuleCat ℤ) ℤ ⥤ CochainComplex (PIP C) ℤ :=
  (D.PWC c).mapHomologicalComplex _

abbrev cwTag (X : CochainComplex (ModuleCat ℤ) ℤ) :
    CTags (castOut C) ((D.PW.mapHomologicalComplex _).obj X) :=
  (D.pwTag.chains _).app X

lemma cwTag_term (X i) : (D.cwTag X).term i = (D.wTagObj (X.X i)).outer := rfl

lemma cwTag_map {X Y} (f : X ⟶ Y) :
    (D.cwTag X).Relates (D.cwTag Y)
      (((castOut C).mapHomologicalComplex _).map ((D.PW.mapHomologicalComplex _).map f))
      (fun c => (D.CWC c).map f) :=
  (D.pwTag.chains _).relates_map f

instance (X) : IsIso (D.cwTag X).bf := by
  have : ∀ i, IsIso ((D.cwTag X).bf.f i) := by
    intro i; change IsIso (D.pwTag.bf.app (X.X i)); infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Wire comparison on cohomology: once the input cohomology group
is finite, there is no discrepancy there. -/
lemma cwTag_ba (X : CochainComplex (ModuleCat ℤ) ℤ) (i)
    [Finite (X.homology i)] : IsIso (homologyMap (D.cwTag X).ba i) := by
  let B := D.PWC .b
  let A := D.PW ⋙ castOut C
  let τ : B ⟶ A := D.pwTag.ba
  have : Module.Finite ℤ (X.homology i) := Module.Finite.of_finite
  have : IsIso (τ.app (X.homology i)) := D.pwTag_ba _
  change IsIso (homologyMap ((NatTrans.mapHomologicalComplex τ _).app X) i)
  rw [← isIso_comp_left_iff (mapHomologyIso X B i).inv,
      ← mapHomologyIso_inv_naturality_natTrans]
  infer_instance


/-- At finite coefficients, formal agrees with actual. -/
def pwIso (M : ModuleCat ℤ) [Finite M] :
    (D.PWC .f).obj M ≅ (castOut C).obj (D.PW.obj M) :=
  have : Module.Finite ℤ M := Module.Finite.of_finite
  have := D.pwTag_ba M
  let e := asIso (D.pwTag.ba.app M)
  (asIso (D.pwTag.bf.app M)).symm ≪≫ e

end

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
